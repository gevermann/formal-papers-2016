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

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_1605_08667.RegimeModel
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Stable.SecondMoment

/-!
# Cumulative Second-Moment Process, Two-Segment OLS, and Squared-Quantile Test

This module formalizes the cumulative empirical second-moment regime-variance baseline of Gajda,
Sikora, and Wyłomańska (`\cite{gsw}`), its heavy-tailed comparison against $V_j$, the two-segment
ordinary least-squares change-point criterion, and the squared-observation quantile band test
statistic for `arXiv:1605.08667v1` (*Structural break detection method based on the Adaptive
Regression Splines technique*, by Daniel Kucharczyk, Agnieszka Wyłomańska, and Radosław Zimroz).

For $X = (X_0, \ldots, X_{n-1})$ with change-point index $l \le n$, $C_j = \sum_{i < j} X_i^2$
tracks prefix empirical second moments. Under finite second raw moments $\sigma_T^2, \sigma_Y^2$,
$\mathbb{E}[C_j]$ follows a continuous hockey-stick profile with knot at $l$ and post-break shift
$l (\sigma_T^2 - \sigma_Y^2)$; in Lévy $\alpha$-stable regimes with $\alpha \in (1, 2)$ and
positive scale, $C_j$ is non-integrable for $j \ge 1$ while $V_j$ remains integrable everywhere.
Fitting affine lines by least squares on $\{1, \ldots, k\}$ and $\{k + 1, \ldots, n\}$ and summing
their minimum residual sums of squares (`gswTotalRSS`) identifies $l$, while for atomless $\mu$ and
$\alpha \in (0, 1)$ the post-break count $B$ of squared observations in
$[q_{\alpha/2}, q_{1 - \alpha/2}]$ has exact $\mathrm{Binomial}(n - l, 1 - \alpha)$ null law.

## Main declarations

- **Cumulative second-moment process**: `Papers.arxiv_1605_08667.cumSqStat`,
  `cumSqStat_succ_of_lt`, `cumSqStat_of_le`, `cumSqStat_nonneg`, `cumSqStat_mono`,
  `cumSqStat_const_mul`, `measurable_cumSqStat`, `cumSqVec`.
- **Expectations and heavy-tailed contrast**: `IsTwoRegimeSample.integrable_cumSqStat`,
  `IsTwoRegimeSample.integral_cumSqStat_of_le_break`,
  `IsTwoRegimeSample.integral_cumSqStat_of_break_le`,
  `IsTwoRegimeSample.integral_cumSqStat_of_break_le_eq_add_shift`,
  `IsTwoRegimeSample.integral_cumSqStat_eq_hockeyStick`,
  `IsTwoRegimeSample.integral_cumSqStat_of_second_moment_eq`,
  `IsHomogeneousSample.integral_cumSqStat`,
  `IsTwoRegimeSample.not_integrable_cumSqStat_of_preBreak`,
  `IsTwoRegimeSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure`.
- **Two-segment OLS RSS and break identification**: `Papers.arxiv_1605_08667.prefixSegmentRSS`,
  `suffixSegmentRSS`, `prefixLineMinRSS`, `suffixLineMinRSS`, `exists_eq_prefixLineMinRSS`,
  `exists_eq_suffixLineMinRSS`, `prefixLineMinRSS_of_le_two`, `suffixLineMinRSS_of_sub_le_two`,
  `prefixLineMinRSS_mono`, `suffixLineMinRSS_anti`, `gswTotalRSS`, `expectedCumSqVec`,
  `gswTotalRSS_expectedCumSqVec_self`, `gswTotalRSS_expectedCumSqVec_pred`,
  `gswTotalRSS_expectedCumSqVec_pos_of_ne`, `gswTotalRSS_expectedCumSqVec_eq_zero_iff`.
- **Squared-observation quantiles and binomial null law**: `Papers.arxiv_1605_08667.sqLaw`,
  `noAtoms_sqLaw`, `sqLowerQuantile`, `sqUpperQuantile`, `sqLowerQuantile_scaleLaw`,
  `sqUpperQuantile_scaleLaw`, `measureReal_Icc_sqLowerQuantile_sqUpperQuantile`,
  `measureReal_sq_mem_Icc_sqLowerQuantile_sqUpperQuantile`, `quantileBandCount`, `gswQuantileStat`,
  `gswQuantileStat_scaleLaw`, `IsHomogeneousSample.hasLaw_gswQuantileStat`,
  `IsTwoRegimeSample.hasLaw_gswQuantileStat_of_forall_cdf_eq`.

## Source correspondence

From `kucharczyk_wylomanska_zimroz.tex` (`arXiv:1605.08667v1`):

- Section 2.2, `\label{sec:GajdaEtAll}`, `\label{eq:GajdaEtAllStats}` (lines 326–330): `cumSqStat`,
  `cumSqStat_succ_of_lt`, `cumSqStat_of_le`, `cumSqStat_const_mul`, `cumSqVec`.
- Section 2.2, `\label{eq:EGajdaEtAllStats}` (lines 331–342) and Section 2.3 (lines 361–372):
  `IsTwoRegimeSample.integrable_cumSqStat`, `IsTwoRegimeSample.integral_cumSqStat_of_le_break`,
  `IsTwoRegimeSample.integral_cumSqStat_of_break_le`,
  `IsTwoRegimeSample.integral_cumSqStat_of_break_le_eq_add_shift`,
  `IsTwoRegimeSample.integral_cumSqStat_eq_hockeyStick`,
  `IsTwoRegimeSample.integral_cumSqStat_of_second_moment_eq`,
  `IsHomogeneousSample.integral_cumSqStat`,
  `IsTwoRegimeSample.not_integrable_cumSqStat_of_preBreak`,
  `IsTwoRegimeSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure`.
- Section 2.2, `\label{eq:hatGajda}` (lines 343–347): `prefixSegmentRSS`, `suffixSegmentRSS`,
  `prefixLineMinRSS`, `suffixLineMinRSS`, `exists_eq_prefixLineMinRSS`,
  `exists_eq_suffixLineMinRSS`, `gswTotalRSS`, `expectedCumSqVec`,
  `gswTotalRSS_expectedCumSqVec_self`, `gswTotalRSS_expectedCumSqVec_pred`,
  `gswTotalRSS_expectedCumSqVec_pos_of_ne`.
- Section 2.2, line 350 and `\label{eq:quantileTestStats}` (lines 348–360): `sqLaw`,
  `noAtoms_sqLaw`, `sqLowerQuantile`, `sqUpperQuantile`, `sqLowerQuantile_scaleLaw`,
  `sqUpperQuantile_scaleLaw`, `measureReal_Icc_sqLowerQuantile_sqUpperQuantile`,
  `quantileBandCount`, `gswQuantileStat`, `IsHomogeneousSample.hasLaw_gswQuantileStat`,
  `IsTwoRegimeSample.hasLaw_gswQuantileStat_of_forall_cdf_eq`.

## Formalization notes

Section 2.2 of `arXiv:1605.08667v1` summarizes `\cite{gsw}` with three statement discrepancies
repaired here:

1. **Post-break expectation and infinite-moment remark in `\label{eq:EGajdaEtAllStats}`
   (lines 332–342)**: Eq. (15) writes $E(C_j) = j \sigma_Y^2$ for $j > l$. Summing all squares up
   to $j$ yields $E(C_j) = l \sigma_T^2 + (j - l) \sigma_Y^2 = j \sigma_Y^2 + l (\sigma_T^2 -
   \sigma_Y^2)$ (consistent with line 342 at $\sigma_T^2 = \sigma_Y^2$ and Section 2.3). Moreover,
   line 342 remarks that similar behaviour holds under infinite second moments; in $L^1(P)$, when
   $l \ge 1$ and $T$ has infinite second moment, $C_j$ is non-integrable for every $j \ge 1$.
2. **Sign between segment residual sums of squares in `\label{eq:hatGajda}` (lines 344–346)**:
   Eq. (16) prints a minus sign between the prefix and suffix residual sums of squares. Because the
   minimized prefix error is monotone in $k$ (vanishing for $k \le 2$) and the minimized suffix
   error is antitone in $k$, subtraction favors boundary cuts $k \le 2$; summing both residual sums
   of squares (`gswTotalRSS`) uniquely identifies the break knot on noiseless trajectories.
3. **Upper quantile threshold in line 350 and `\label{eq:quantileTestStats}` (lines 348–359)**:
   Line 348 introduces $q_{\alpha/2}$ and $q_{1 - \alpha/2}$, whereas the displayed equations print
   the upper endpoint as $1 - q_{\alpha/2}$ instead of $q_{1 - \alpha/2}$. Using $q_{1 - \alpha/2}$
   (`sqUpperQuantile`) restores scale equivariance, exact coverage $1 - \alpha$, and the exact
   $\mathrm{Binomial}(n - l, 1 - \alpha)$ null law.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1605_08667

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Cumulative empirical second-moment process -/

section CumSqStat

/-- Cumulative empirical second-moment process $C_j = \sum_{i < j} x_i^2$ of `x : Fin n → ℝ`. -/
def cumSqStat {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), (x i) ^ 2

lemma cumSqStat_def {n : ℕ} (x : Fin n → ℝ) (j : ℕ) :
    cumSqStat x j = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), (x i) ^ 2 := rfl

@[simp, grind =]
lemma cumSqStat_zero {n : ℕ} (x : Fin n → ℝ) : cumSqStat x 0 = 0 := by simp [cumSqStat_def]

/-- One-step prefix recurrence for `cumSqStat` when `j < n`. -/
theorem cumSqStat_succ_of_lt {n : ℕ} (x : Fin n → ℝ) {j : ℕ} (hj : j < n) :
    cumSqStat x (j + 1) = cumSqStat x j + (x ⟨j, hj⟩) ^ 2 := by
  rw [cumSqStat_def, cumSqStat_def]
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ i.val < j + 1) =
      insert (⟨j, hj⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.val < j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

/-- Stabilization of `cumSqStat` once `n ≤ j`: the sum ranges over all `i : Fin n`. -/
theorem cumSqStat_of_le {n : ℕ} (x : Fin n → ℝ) {j : ℕ} (hj : n ≤ j) :
    cumSqStat x j = ∑ i : Fin n, (x i) ^ 2 := by
  rw [cumSqStat_def]; congr 1; ext i; simp [lt_of_lt_of_le i.isLt hj]

/-- Nonnegativity of `cumSqStat`. -/
theorem cumSqStat_nonneg {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : 0 ≤ cumSqStat x j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Prefix-index monotonicity of `cumSqStat x`. -/
theorem cumSqStat_mono {n : ℕ} (x : Fin n → ℝ) : Monotone (cumSqStat x) := fun _ _ hj ↦ by
  rw [cumSqStat_def, cumSqStat_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ sq_nonneg _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi hj

/-- Sign invariance of `cumSqStat`: negating every coordinate leaves `cumSqStat` unchanged. -/
@[simp]
theorem cumSqStat_neg {n : ℕ} (x : Fin n → ℝ) (j : ℕ) :
    cumSqStat (fun i ↦ -x i) j = cumSqStat x j := by simp [cumSqStat_def]

/-- Quadratic scale equivariance: scaling `x` by `s` scales `cumSqStat` by `s ^ 2`. -/
theorem cumSqStat_const_mul {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (j : ℕ) :
    cumSqStat (fun i ↦ s * x i) j = s ^ 2 * cumSqStat x j := by
  rw [cumSqStat_def, cumSqStat_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2

/-- `cumSqStat · j` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_cumSqStat {n : ℕ} (j : ℕ) : Measurable (fun x : Fin n → ℝ ↦ cumSqStat x j) := by
  rw [funext fun x ↦ cumSqStat_def x j]; fun_prop

/-- Trajectory vector `(C_1, …, C_n) : Fin n → ℝ` evaluating `cumSqStat x` at `j.val + 1`. -/
def cumSqVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun j ↦ cumSqStat x (j.val + 1)

lemma cumSqVec_def {n : ℕ} (x : Fin n → ℝ) : cumSqVec x = fun j ↦ cumSqStat x (j.val + 1) := rfl

@[simp, grind =]
lemma cumSqVec_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    cumSqVec x j = cumSqStat x (j.val + 1) := rfl

/-- `cumSqVec` is Borel measurable from `Fin n → ℝ` to `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_cumSqVec {n : ℕ} : Measurable (cumSqVec (n := n)) :=
  Measurable.of_eval fun j ↦ measurable_cumSqStat (j.val + 1)

end CumSqStat

/-! ### Repaired second-moment expectations and heavy-tailed divergence contrast -/

section CumSqMomentsAndHeavyTails

private lemma card_filter_val_lt_eq {n j : ℕ} (hjn : j ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < j).card = j := by
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hjn]

private lemma card_filter_val_Ico_eq {n l j : ℕ} (hlj : l ≤ j) (hjn : j ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j).card = j - l := by
  have hunion : (Finset.univ.filter fun i : Fin n ↦ i.val < j) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < l) ∪
        (Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < l)
      (Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_filter_val_lt_eq hjn,
    card_filter_val_lt_eq (hlj.trans hjn)] at hcard
  omega

/-- Under `IsTwoRegimeSample X l μT μY P` with integrable second raw moments under `μT` and `μY`,
`cumSqStat (X · ω) j` is `P`-integrable for every `j : ℕ`. -/
theorem IsTwoRegimeSample.integrable_cumSqStat {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY) (j : ℕ) :
    Integrable (fun ω ↦ cumSqStat (X · ω) j) P := by
  rw [funext fun ω ↦ cumSqStat_def (X · ω) j]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  rcases lt_or_ge i.val l with hi | hi
  · exact (h.hasLaw_of_lt i hi).integrable_fun_comp hT
  · exact (h.hasLaw_of_le i hi).integrable_fun_comp hY

/-- Pre-break expectation of `cumSqStat`: for `j ≤ l` and integrable pre-break second moment,
`∫ ω, cumSqStat (X · ω) j ∂P = j * ∫ u, u ^ 2 ∂μT`. -/
theorem IsTwoRegimeSample.integral_cumSqStat_of_le_break {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    {j : ℕ} (hjl : j ≤ l) :
    ∫ ω, cumSqStat (X · ω) j ∂P = (j : ℝ) * ∫ u, u ^ 2 ∂μT := by
  let S := Finset.univ.filter fun i : Fin n ↦ i.val < j
  have hint : ∀ i ∈ S, Integrable (fun ω ↦ (X i ω) ^ 2) P := fun i hi ↦
    (h.hasLaw_of_lt i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hjl)).integrable_fun_comp hT
  rw [funext fun ω ↦ cumSqStat_def (X · ω) j, integral_finsetSum S hint]
  have heq : ∀ i ∈ S, (∫ ω, (X i ω) ^ 2 ∂P) = ∫ u, u ^ 2 ∂μT := fun i hi ↦
    (h.hasLaw_of_lt i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hjl)).integral_comp
      (f := fun u : ℝ ↦ u ^ 2) (by fun_prop)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, card_filter_val_lt_eq (hjl.trans h.le_length),
    nsmul_eq_mul]

/-- Post-break expectation of `cumSqStat` for `l ≤ j ≤ n` under integrable regime second moments. -/
theorem IsTwoRegimeSample.integral_cumSqStat_of_break_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY) {j : ℕ} (hlj : l ≤ j) (hjn : j ≤ n) :
    ∫ ω, cumSqStat (X · ω) j ∂P =
      (l : ℝ) * (∫ u, u ^ 2 ∂μT) + ((j : ℝ) - (l : ℝ)) * (∫ u, u ^ 2 ∂μY) := by
  let S₁ := Finset.univ.filter fun i : Fin n ↦ i.val < l
  let S₂ := Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; omega
  have hunion : (Finset.univ.filter fun i : Fin n ↦ i.val < j) = S₁ ∪ S₂ := by
    ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hint : ∀ i ∈ S₁ ∪ S₂, Integrable (fun ω ↦ (X i ω) ^ 2) P := fun i _ ↦
    (lt_or_ge i.val l).elim (fun hi ↦ (h.hasLaw_of_lt i hi).integrable_fun_comp hT)
      (fun hi ↦ (h.hasLaw_of_le i hi).integrable_fun_comp hY)
  rw [funext fun ω ↦ cumSqStat_def (X · ω) j,
    integral_finsetSum _ (fun i hi ↦ hint i (hunion ▸ hi)), hunion, Finset.sum_union hdisj]
  have heq₁ : ∀ i ∈ S₁, (∫ ω, (X i ω) ^ 2 ∂P) = ∫ u, u ^ 2 ∂μT := fun i hi ↦
    (h.hasLaw_of_lt i (Finset.mem_filter.mp hi).2).integral_comp (f := (· ^ 2)) (by fun_prop)
  have heq₂ : ∀ i ∈ S₂, (∫ ω, (X i ω) ^ 2 ∂P) = ∫ u, u ^ 2 ∂μY := fun i hi ↦
    (h.hasLaw_of_le i (Finset.mem_filter.mp hi).2.1).integral_comp (f := (· ^ 2)) (by fun_prop)
  rw [Finset.sum_congr rfl heq₁, Finset.sum_congr rfl heq₂, Finset.sum_const, Finset.sum_const,
    card_filter_val_lt_eq h.le_length, card_filter_val_Ico_eq hlj hjn, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hlj]

/-- Post-break expectation of `cumSqStat` written as `j * ∫ u, u ^ 2 ∂μY` plus the explicit
pre-break intercept shift `l * (∫ u, u ^ 2 ∂μT - ∫ u, u ^ 2 ∂μY)`. -/
theorem IsTwoRegimeSample.integral_cumSqStat_of_break_le_eq_add_shift {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY) {j : ℕ} (hlj : l ≤ j) (hjn : j ≤ n) :
    ∫ ω, cumSqStat (X · ω) j ∂P =
      (j : ℝ) * (∫ u, u ^ 2 ∂μY) + (l : ℝ) * ((∫ u, u ^ 2 ∂μT) - (∫ u, u ^ 2 ∂μY)) := by
  rw [h.integral_cumSqStat_of_break_le hT hY hlj hjn]; ring

/-- Whenever `0 < l`, `l ≤ j ≤ n`, and the regime second moments differ,
`∫ ω, cumSqStat (X · ω) j ∂P` strictly differs from the unshifted multiple `j * ∫ u, u ^ 2 ∂μY`. -/
theorem IsTwoRegimeSample.integral_cumSqStat_ne_mul_of_ne {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY) (hl : 0 < l) {j : ℕ} (hlj : l ≤ j)
    (hjn : j ≤ n) (hmom : (∫ u, u ^ 2 ∂μT) ≠ ∫ u, u ^ 2 ∂μY) :
    (∫ ω, cumSqStat (X · ω) j ∂P) ≠ (j : ℝ) * ∫ u, u ^ 2 ∂μY := by
  rw [h.integral_cumSqStat_of_break_le_eq_add_shift hT hY hlj hjn]; intro heq
  rcases mul_eq_zero.mp (by linarith : (l : ℝ) * ((∫ u, u ^ 2 ∂μT) - (∫ u, u ^ 2 ∂μY)) = 0) with
    hl0 | hsub
  · exact (Nat.cast_pos.mpr hl).ne' hl0
  · exact hmom (sub_eq_zero.mp hsub)

/-- Unified hockey-stick regression spline expectation identity for `cumSqStat` across all `j ≤ n`
in terms of `max 0 (j - l)` and `max 0 (l - j)`. -/
theorem IsTwoRegimeSample.integral_cumSqStat_eq_hockeyStick {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY) {j : ℕ} (hjn : j ≤ n) :
    ∫ ω, cumSqStat (X · ω) j ∂P =
      (l : ℝ) * (∫ u, u ^ 2 ∂μT) +
        (∫ u, u ^ 2 ∂μY) * max 0 ((j : ℝ) - (l : ℝ)) -
        (∫ u, u ^ 2 ∂μT) * max 0 ((l : ℝ) - (j : ℝ)) := by
  rcases le_total j l with hjl | hlj
  · have hjlR : (j : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hjl
    rw [h.integral_cumSqStat_of_le_break hT hjl,
      max_eq_left (sub_nonpos.mpr hjlR), max_eq_right (sub_nonneg.mpr hjlR)]; ring
  · have hljR : (l : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlj
    rw [h.integral_cumSqStat_of_break_le hT hY hlj hjn,
      max_eq_right (sub_nonneg.mpr hljR), max_eq_left (sub_nonpos.mpr hljR)]; ring

/-- When the pre-break and post-break second raw moments coincide, the intercept shift vanishes and
`∫ ω, cumSqStat (X · ω) j ∂P = j * ∫ u, u ^ 2 ∂μT` for all `j ≤ n`. -/
theorem IsTwoRegimeSample.integral_cumSqStat_of_second_moment_eq {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY)
    (hmom : (∫ u, u ^ 2 ∂μT) = ∫ u, u ^ 2 ∂μY) {j : ℕ} (hjn : j ≤ n) :
    ∫ ω, cumSqStat (X · ω) j ∂P = (j : ℝ) * ∫ u, u ^ 2 ∂μT := by
  rcases le_total j l with hjl | hlj
  · exact h.integral_cumSqStat_of_le_break hT hjl
  · rw [h.integral_cumSqStat_of_break_le hT hY hlj hjn, ← hmom]; ring

/-- Under a homogeneous sample `IsHomogeneousSample X μ P` with finite second moment, the
expectation of `cumSqStat (X · ω) j` is linear in `j ≤ n` with zero shift. -/
theorem IsHomogeneousSample.integral_cumSqStat {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (h : IsHomogeneousSample X μ P) (hμ : Integrable (fun u : ℝ ↦ u ^ 2) μ)
    {j : ℕ} (hjn : j ≤ n) :
    ∫ ω, cumSqStat (X · ω) j ∂P = (j : ℝ) * ∫ u, u ^ 2 ∂μ :=
  (h.isTwoRegimeSample le_rfl).integral_cumSqStat_of_le_break hμ hjn

private lemma not_integrable_cumSqStat_of_coord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {ν : Measure ℝ} {P : Measure Ω} (i : Fin n) {j : ℕ} (hij : i.val < j)
    (hlaw : HasLaw (X i) ν P) (hnot : ¬ Integrable (fun u : ℝ ↦ u ^ 2) ν) :
    ¬ Integrable (fun ω ↦ cumSqStat (X · ω) j) P := fun hint ↦ by
  have haesm : AEStronglyMeasurable (fun ω ↦ (X i ω) ^ 2) P :=
    ((continuous_pow 2).measurable.comp_aemeasurable hlaw.aemeasurable).aestronglyMeasurable
  have hint_i : Integrable (fun ω ↦ (X i ω) ^ 2) P :=
    hint.mono' haesm (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X i ω)), cumSqStat_def]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (X k ω))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩))
  have hint_map : Integrable (fun u : ℝ ↦ u ^ 2) (P.map (X i)) :=
    (integrable_map_measure (f := X i) (g := fun u : ℝ ↦ u ^ 2)
      (continuous_pow 2).aestronglyMeasurable hlaw.aemeasurable).mpr hint_i
  exact hnot (hlaw.map_eq ▸ hint_map)

/-- Non-integrability of `cumSqStat` from a heavy-tailed pre-break regime (`0 < l`, `0 < j`). -/
theorem IsTwoRegimeSample.not_integrable_cumSqStat_of_preBreak {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : 0 < l) {j : ℕ} (hj : 0 < j)
    (hnotT : ¬ Integrable (fun u : ℝ ↦ u ^ 2) μT) :
    ¬ Integrable (fun ω ↦ cumSqStat (X · ω) j) P :=
  not_integrable_cumSqStat_of_coord ⟨0, hl.trans_le h.le_length⟩ hj
    (h.hasLaw_of_lt ⟨0, hl.trans_le h.le_length⟩ hl) hnotT

/-- Non-integrability of `cumSqStat` from a heavy-tailed post-break regime (`l < n`, `l < j`). -/
theorem IsTwoRegimeSample.not_integrable_cumSqStat_of_postBreak {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hln : l < n) {j : ℕ} (hlj : l < j)
    (hnotY : ¬ Integrable (fun u : ℝ ↦ u ^ 2) μY) :
    ¬ Integrable (fun ω ↦ cumSqStat (X · ω) j) P :=
  not_integrable_cumSqStat_of_coord ⟨l, hln⟩ hlj (h.hasLaw_of_le ⟨l, hln⟩ le_rfl) hnotY

/-- Heavy-tailed moment-existence contrast on Lévy $\alpha$-stable two-regime samples: when the
pre-break law is `stableMeasure α₁ β₁ s₁ m₁` with `α₁ ∈ (1, 2)` and `0 < s₁` (`0 < l`) and the
post-break law is `stableMeasure α₂ β₂ s₂ m₂` with `α₂ ∈ (1, 2]`, `cumAbsDevMedian` is
`P`-integrable at every `j : ℕ`, whereas `cumSqStat` is not `P`-integrable at any `1 ≤ j`. -/
theorem IsTwoRegimeSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ}
    {α₁ β₁ : ℝ} {s₁ : ℝ≥0} {m₁ : ℝ} {α₂ β₂ : ℝ} {s₂ : ℝ≥0} {m₂ : ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l
      (TauCeti.Probability.stableMeasure α₁ β₁ s₁ m₁)
      (TauCeti.Probability.stableMeasure α₂ β₂ s₂ m₂) P)
    (hl : 0 < l) (hα₁ : α₁ ∈ Set.Ioo 1 2) (hβ₁ : |β₁| ≤ 1) (hs₁ : 0 < s₁)
    (hα₂ : α₂ ∈ Set.Ioc 1 2) (hβ₂ : |β₂| ≤ 1) :
    (∀ j : ℕ, Integrable (fun ω ↦ cumAbsDevMedian (X · ω) j) P) ∧
      (∀ j : ℕ, 1 ≤ j → ¬ Integrable (fun ω ↦ cumSqStat (X · ω) j) P) := by
  have hnotSqT : ¬ Integrable (fun u : ℝ ↦ u ^ 2)
      (TauCeti.Probability.stableMeasure α₁ β₁ s₁ m₁) := by
    rw [TauCeti.Probability.integrable_sq_stableMeasure_iff ⟨zero_lt_one.trans hα₁.1, hα₁.2.le⟩ hβ₁]
    exact fun h ↦ h.elim hs₁.ne' hα₁.2.ne
  exact ⟨h.integrable_cumAbsDevMedian
    (integrable_id_stableMeasure_of_one_lt ⟨hα₁.1, hα₁.2.le⟩ hβ₁)
    (integrable_id_stableMeasure_of_one_lt hα₂ hβ₂),
    fun j hj ↦ h.not_integrable_cumSqStat_of_preBreak hl hj hnotSqT⟩

/-- Homogeneous heavy-tailed Lévy $\alpha$-stable contrast for i.i.d. samples of positive length
drawn from `stableMeasure α β s m` with `α ∈ (1, 2)`, `|β| ≤ 1`, and `0 < s`. -/
theorem IsHomogeneousSample.integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure
    {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ}
    {α β : ℝ} {s : ℝ≥0} {m : ℝ} {P : Measure Ω}
    (h : IsHomogeneousSample X (TauCeti.Probability.stableMeasure α β s m) P)
    (hα : α ∈ Set.Ioo 1 2) (hβ : |β| ≤ 1) (hs : 0 < s) :
    (∀ j : ℕ, Integrable (fun ω ↦ cumAbsDevMedian (X · ω) j) P) ∧
      (∀ j : ℕ, 1 ≤ j → ¬ Integrable (fun ω ↦ cumSqStat (X · ω) j) P) :=
  (h.isTwoRegimeSample le_rfl).integrable_cumAbsDevMedian_and_not_integrable_cumSqStat_stableMeasure
    (Nat.pos_of_ne_zero (NeZero.ne n)) hα hβ hs ⟨hα.1, hα.2.le⟩ hβ

end CumSqMomentsAndHeavyTails

/-! ### Two-segment linear regression RSS and GSW change-point objective -/

section TwoSegmentRSS

private def finsetSegmentRSS {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ j ∈ S, (c j - (a + b * ((j.val : ℝ) + 1))) ^ 2

private lemma finsetSegmentRSS_nonneg {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) (a b : ℝ) :
    0 ≤ finsetSegmentRSS S c a b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma bddBelow_range_finsetSegmentRSS {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) :
    BddBelow (Set.range fun p : ℝ × ℝ ↦ finsetSegmentRSS S c p.1 p.2) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact finsetSegmentRSS_nonneg S c p.1 p.2⟩

private lemma exists_eq_ciInf_finsetSegmentRSS {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) :
    ∃ a b : ℝ, finsetSegmentRSS S c a b = ⨅ p : ℝ × ℝ, finsetSegmentRSS S c p.1 p.2 := by
  let φ : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun p ↦ WithLp.toLp 2 fun j : Fin n ↦
        if j ∈ S then p.1 + p.2 * ((j.val : ℝ) + 1) else 0
      map_add' := fun p q ↦ by
        ext j; simp only [WithLp.ofLp_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> ring
      map_smul' := fun r p ↦ by
        ext j; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; split_ifs <;> ring }
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range φ
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ if j ∈ S then c j else 0
  have hnorm_sq : ∀ p : ℝ × ℝ, ‖y - φ p‖ ^ 2 = finsetSegmentRSS S c p.1 p.2 := fun p ↦ by
    rw [EuclideanSpace.norm_sq_eq, finsetSegmentRSS]
    have hterm : (∑ j : Fin n, ‖(y - φ p).ofLp j‖ ^ 2) =
        ∑ j : Fin n, if j ∈ S then (c j - (p.1 + p.2 * ((j.val : ℝ) + 1))) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ S <;> simp [y, φ, hj, Real.norm_eq_abs, sq_abs]
    rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨v, hvU, hvmin⟩ := U.exists_norm_eq_iInf_of_complete_subspace
    U.isComplete_of_finiteDimensional y
  obtain ⟨⟨a, b⟩, rfl⟩ := LinearMap.mem_range.mp hvU
  refine ⟨a, b, le_antisymm (le_ciInf fun p ↦ ?_)
    (ciInf_le (bddBelow_range_finsetSegmentRSS S c) (a, b))⟩
  have hmin : ‖y - φ (a, b)‖ ≤ ‖y - φ p‖ := by
    rw [hvmin]
    exact ciInf_le (f := fun w : U ↦ ‖y - (w : EuclideanSpace ℝ (Fin n))‖)
      ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨φ p, LinearMap.mem_range_self φ p⟩
  simpa only [hnorm_sq] using pow_le_pow_left₀ (norm_nonneg _) hmin 2

private lemma ciInf_finsetSegmentRSS_eq_zero_iff {n : ℕ} (S : Finset (Fin n)) (c : Fin n → ℝ) :
    (⨅ p : ℝ × ℝ, finsetSegmentRSS S c p.1 p.2) = 0 ↔
      ∃ a b : ℝ, ∀ j ∈ S, c j = a + b * ((j.val : ℝ) + 1) := by
  refine ⟨fun h0 ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_eq_ciInf_finsetSegmentRSS S c
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (c j - (a + b * ((j.val : ℝ) + 1)))).mp (hab.trans h0)
    exact ⟨a, b, fun j hj ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j hj))⟩
  · have hzero : finsetSegmentRSS S c a b = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hab j hj]; ring
    exact le_antisymm ((ciInf_le (bddBelow_range_finsetSegmentRSS S c) (a, b)).trans_eq hzero)
      (le_ciInf fun p ↦ finsetSegmentRSS_nonneg S c p.1 p.2)

private lemma exists_line_of_card_le_two {n : ℕ} {S : Finset (Fin n)} (c : Fin n → ℝ)
    (hcard : S.card ≤ 2) : ∃ a b : ℝ, ∀ j ∈ S, c j = a + b * ((j.val : ℝ) + 1) := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0; exact ⟨0, 0, by simp [h0]⟩
  · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
    exact ⟨c j₀, 0, fun j hj ↦ by simp [Finset.mem_singleton.mp hj]⟩
  · obtain ⟨j₀, j₁, hne, rfl⟩ := Finset.card_eq_two.mp h2
    let x₀ : ℝ := (j₀.val : ℝ) + 1
    let x₁ : ℝ := (j₁.val : ℝ) + 1
    have hxne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hne (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [heq])))
    let b : ℝ := (c j₁ - c j₀) / (x₁ - x₀)
    refine ⟨c j₀ - b * x₀, b, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj₁
    · dsimp only [x₀]; ring
    · rw [Finset.mem_singleton.mp hj₁]
      have hmul : b * (x₁ - x₀) = c j₁ - c j₀ := div_mul_cancel₀ (c j₁ - c j₀) hxne
      dsimp only [x₀, x₁] at hmul ⊢; linarith

/-- Prefix segment residual sum of squares $\sum_{j < k} (c_j - (a + b (j + 1)))^2$. -/
def prefixSegmentRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (c j - (a + b * ((j.val : ℝ) + 1))) ^ 2

lemma prefixSegmentRSS_def {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    prefixSegmentRSS c k a b =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
        (c j - (a + b * ((j.val : ℝ) + 1))) ^ 2 := rfl

@[simp, grind =]
lemma prefixSegmentRSS_zero {n : ℕ} (c : Fin n → ℝ) (a b : ℝ) :
    prefixSegmentRSS c 0 a b = 0 := by simp [prefixSegmentRSS_def]

/-- Nonnegativity of `prefixSegmentRSS`. -/
theorem prefixSegmentRSS_nonneg {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    0 ≤ prefixSegmentRSS c k a b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Suffix segment residual sum of squares $\sum_{k \le j} (c_j - (a + b (j + 1)))^2$. -/
def suffixSegmentRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val), (c j - (a + b * ((j.val : ℝ) + 1))) ^ 2

lemma suffixSegmentRSS_def {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    suffixSegmentRSS c k a b =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val),
        (c j - (a + b * ((j.val : ℝ) + 1))) ^ 2 := rfl

/-- `suffixSegmentRSS` vanishes whenever `n ≤ k`. -/
theorem suffixSegmentRSS_of_le {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) (a b : ℝ) :
    suffixSegmentRSS c k a b = 0 := by
  rw [suffixSegmentRSS_def]
  exact Finset.sum_eq_zero fun j hj ↦ absurd
    (lt_of_lt_of_le j.isLt hk) (not_lt.mpr (Finset.mem_filter.mp hj).2)

@[simp, grind =]
lemma suffixSegmentRSS_self {n : ℕ} (c : Fin n → ℝ) (a b : ℝ) :
    suffixSegmentRSS c n a b = 0 := suffixSegmentRSS_of_le c le_rfl a b

/-- Nonnegativity of `suffixSegmentRSS`. -/
theorem suffixSegmentRSS_nonneg {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    0 ≤ suffixSegmentRSS c k a b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Partition identity: for common `(a, b)`, `prefixSegmentRSS` and `suffixSegmentRSS` sum to the
full-sample residual sum of squares across all `j : Fin n`. -/
theorem prefixSegmentRSS_add_suffixSegmentRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    prefixSegmentRSS c k a b + suffixSegmentRSS c k a b =
      ∑ j : Fin n, (c j - (a + b * ((j.val : ℝ) + 1))) ^ 2 := by
  rw [prefixSegmentRSS_def, suffixSegmentRSS_def]; simp only [← not_lt]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < k) _

/-- Minimum OLS residual sum of squares over affine lines fitted to `{j : Fin n | j.val < k}`. -/
def prefixLineMinRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ :=
  ⨅ p : ℝ × ℝ, prefixSegmentRSS c k p.1 p.2

lemma prefixLineMinRSS_def {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    prefixLineMinRSS c k = ⨅ p : ℝ × ℝ, prefixSegmentRSS c k p.1 p.2 := rfl

/-- Minimum OLS residual sum of squares over affine lines fitted to `{j : Fin n | k ≤ j.val}`. -/
def suffixLineMinRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ :=
  ⨅ p : ℝ × ℝ, suffixSegmentRSS c k p.1 p.2

lemma suffixLineMinRSS_def {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    suffixLineMinRSS c k = ⨅ p : ℝ × ℝ, suffixSegmentRSS c k p.1 p.2 := rfl

/-- Attainment of the prefix least-squares infimum `prefixLineMinRSS c k`. -/
theorem exists_eq_prefixLineMinRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    ∃ a b : ℝ, prefixSegmentRSS c k a b = prefixLineMinRSS c k :=
  exists_eq_ciInf_finsetSegmentRSS (Finset.univ.filter fun j : Fin n ↦ j.val < k) c

/-- Attainment of the suffix least-squares infimum `suffixLineMinRSS c k`. -/
theorem exists_eq_suffixLineMinRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    ∃ a b : ℝ, suffixSegmentRSS c k a b = suffixLineMinRSS c k :=
  exists_eq_ciInf_finsetSegmentRSS (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) c

/-- Nonnegativity of `prefixLineMinRSS`. -/
theorem prefixLineMinRSS_nonneg {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : 0 ≤ prefixLineMinRSS c k :=
  le_ciInf fun p ↦ prefixSegmentRSS_nonneg c k p.1 p.2

/-- Nonnegativity of `suffixLineMinRSS`. -/
theorem suffixLineMinRSS_nonneg {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : 0 ≤ suffixLineMinRSS c k :=
  le_ciInf fun p ↦ suffixSegmentRSS_nonneg c k p.1 p.2

/-- `prefixLineMinRSS c k` bounds every candidate affine fit `(a, b)` from below. -/
theorem prefixLineMinRSS_le {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    prefixLineMinRSS c k ≤ prefixSegmentRSS c k a b :=
  ciInf_le (bddBelow_range_finsetSegmentRSS _ c) (a, b)

/-- `suffixLineMinRSS c k` bounds every candidate affine fit `(a, b)` from below. -/
theorem suffixLineMinRSS_le {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (a b : ℝ) :
    suffixLineMinRSS c k ≤ suffixSegmentRSS c k a b :=
  ciInf_le (bddBelow_range_finsetSegmentRSS _ c) (a, b)

/-- `prefixLineMinRSS c k = 0` iff `{j : Fin n | j.val < k}` is collinear in `j.val + 1`. -/
theorem prefixLineMinRSS_eq_zero_iff {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    prefixLineMinRSS c k = 0 ↔
      ∃ a b : ℝ, ∀ j : Fin n, j.val < k → c j = a + b * ((j.val : ℝ) + 1) := by
  simpa [prefixLineMinRSS_def, prefixSegmentRSS_def, finsetSegmentRSS] using
    ciInf_finsetSegmentRSS_eq_zero_iff (Finset.univ.filter fun j : Fin n ↦ j.val < k) c

/-- `suffixLineMinRSS c k = 0` iff `{j : Fin n | k ≤ j.val}` is collinear in `j.val + 1`. -/
theorem suffixLineMinRSS_eq_zero_iff {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    suffixLineMinRSS c k = 0 ↔
      ∃ a b : ℝ, ∀ j : Fin n, k ≤ j.val → c j = a + b * ((j.val : ℝ) + 1) := by
  simpa [suffixLineMinRSS_def, suffixSegmentRSS_def, finsetSegmentRSS] using
    ciInf_finsetSegmentRSS_eq_zero_iff (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) c

/-- Any prefix of at most two points (`k ≤ 2`) has `prefixLineMinRSS c k = 0`. -/
theorem prefixLineMinRSS_of_le_two {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : k ≤ 2) :
    prefixLineMinRSS c k = 0 := by
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.val < k).card ≤ 2 := by
    rw [Fin.card_filter_val_lt]; exact (Nat.min_le_right n k).trans hk
  obtain ⟨a, b, hab⟩ := exists_line_of_card_le_two c hcard
  exact (prefixLineMinRSS_eq_zero_iff c k).mpr
    ⟨a, b, fun j hj ↦ hab j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- Any suffix of at most two points (`n - k ≤ 2`) has `suffixLineMinRSS c k = 0`. -/
theorem suffixLineMinRSS_of_sub_le_two {n : ℕ} (c : Fin n → ℝ) {k : ℕ} (hk : n - k ≤ 2) :
    suffixLineMinRSS c k = 0 := by
  have hcard : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card ≤ 2 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j : Fin n ↦ j.val < k)
    simp only [not_lt, Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at hadd; omega
  obtain ⟨a, b, hab⟩ := exists_line_of_card_le_two c hcard
  exact (suffixLineMinRSS_eq_zero_iff c k).mpr
    ⟨a, b, fun j hj ↦ hab j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- Monotonicity of `prefixLineMinRSS c` in the cut index `k`. -/
theorem prefixLineMinRSS_mono {n : ℕ} (c : Fin n → ℝ) : Monotone (prefixLineMinRSS c) :=
  fun k₁ k₂ hk ↦ le_ciInf fun p ↦ (prefixLineMinRSS_le c k₁ p.1 p.2).trans <| by
    rw [prefixSegmentRSS_def, prefixSegmentRSS_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ sq_nonneg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj hk

/-- Antitonicity of `suffixLineMinRSS c` in the cut index `k`. -/
theorem suffixLineMinRSS_anti {n : ℕ} (c : Fin n → ℝ) : Antitone (suffixLineMinRSS c) :=
  fun k₁ k₂ hk ↦ le_ciInf fun p ↦ (suffixLineMinRSS_le c k₂ p.1 p.2).trans <| by
    rw [suffixSegmentRSS_def, suffixSegmentRSS_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ sq_nonneg _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hk.trans hj

/-- Total two-segment least-squares objective `prefixLineMinRSS c k + suffixLineMinRSS c k`. -/
def gswTotalRSS {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ := prefixLineMinRSS c k + suffixLineMinRSS c k

lemma gswTotalRSS_def {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    gswTotalRSS c k = prefixLineMinRSS c k + suffixLineMinRSS c k := rfl

/-- Nonnegativity of `gswTotalRSS`. -/
theorem gswTotalRSS_nonneg {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : 0 ≤ gswTotalRSS c k :=
  add_nonneg (prefixLineMinRSS_nonneg c k) (suffixLineMinRSS_nonneg c k)

/-- `gswTotalRSS c k = 0` iff both `prefixLineMinRSS c k = 0` and `suffixLineMinRSS c k = 0`. -/
theorem gswTotalRSS_eq_zero_iff {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    gswTotalRSS c k = 0 ↔ prefixLineMinRSS c k = 0 ∧ suffixLineMinRSS c k = 0 := by
  rw [gswTotalRSS_def]
  exact ⟨fun h ↦ ⟨le_antisymm (by linarith [suffixLineMinRSS_nonneg c k])
      (prefixLineMinRSS_nonneg c k),
    le_antisymm (by linarith [prefixLineMinRSS_nonneg c k]) (suffixLineMinRSS_nonneg c k)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, add_zero]⟩

/-- Noiseless expected cumulative second-moment trajectory `(𝔼[C_1], …, 𝔼[C_n]) : Fin n → ℝ` of a
two-regime sample with break index `l` and regime second moments `σTsq` and `σYsq`. -/
def expectedCumSqVec (n l : ℕ) (σTsq σYsq : ℝ) : Fin n → ℝ := fun j ↦
  if j.val + 1 ≤ l then ((j.val : ℝ) + 1) * σTsq
  else (l : ℝ) * σTsq + (((j.val : ℝ) + 1) - (l : ℝ)) * σYsq

lemma expectedCumSqVec_def (n l : ℕ) (σTsq σYsq : ℝ) :
    expectedCumSqVec n l σTsq σYsq = fun j ↦
      if j.val + 1 ≤ l then ((j.val : ℝ) + 1) * σTsq
      else (l : ℝ) * σTsq + (((j.val : ℝ) + 1) - (l : ℝ)) * σYsq := rfl

@[simp, grind =]
lemma expectedCumSqVec_apply_of_le {n l : ℕ} (σTsq σYsq : ℝ) {j : Fin n} (hj : j.val + 1 ≤ l) :
    expectedCumSqVec n l σTsq σYsq j = ((j.val : ℝ) + 1) * σTsq := by
  rw [expectedCumSqVec_def]; exact ite_eq_left hj

@[simp, grind =]
lemma expectedCumSqVec_apply_of_lt {n l : ℕ} (σTsq σYsq : ℝ) {j : Fin n} (hj : l ≤ j.val) :
    expectedCumSqVec n l σTsq σYsq j =
      (l : ℝ) * σTsq + (((j.val : ℝ) + 1) - (l : ℝ)) * σYsq := by
  rw [expectedCumSqVec_def]; exact ite_eq_right (by omega)

/-- Under `IsTwoRegimeSample X l μT μY P` with integrable second moments, the coordinatewise
expectation of `cumSqVec (X · ω)` coincides with `expectedCumSqVec`. -/
theorem IsTwoRegimeSample.integral_cumSqVec_eq_expectedCumSqVec {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (fun u : ℝ ↦ u ^ 2) μT)
    (hY : Integrable (fun u : ℝ ↦ u ^ 2) μY) (j : Fin n) :
    (∫ ω, cumSqVec (X · ω) j ∂P) =
      expectedCumSqVec n l (∫ u, u ^ 2 ∂μT) (∫ u, u ^ 2 ∂μY) j := by
  simp only [cumSqVec_apply, expectedCumSqVec_def]
  split_ifs with hjl
  · simpa [Nat.cast_add, Nat.cast_one] using h.integral_cumSqStat_of_le_break hT hjl
  · simpa [Nat.cast_add, Nat.cast_one] using
      h.integral_cumSqStat_of_break_le hT hY (by omega : l ≤ j.val + 1) j.isLt

/-- At the true break cut `k = l`, `gswTotalRSS` vanishes identically on `expectedCumSqVec`. -/
theorem gswTotalRSS_expectedCumSqVec_self (n l : ℕ) (σTsq σYsq : ℝ) :
    gswTotalRSS (expectedCumSqVec n l σTsq σYsq) l = 0 := by
  rw [gswTotalRSS_eq_zero_iff, prefixLineMinRSS_eq_zero_iff, suffixLineMinRSS_eq_zero_iff]
  refine ⟨⟨0, σTsq, fun j hj ↦ ?_⟩, ⟨(l : ℝ) * (σTsq - σYsq), σYsq, fun j hj ↦ ?_⟩⟩
  · rw [expectedCumSqVec_apply_of_le σTsq σYsq (by omega)]; ring
  · rw [expectedCumSqVec_apply_of_lt σTsq σYsq hj]; ring

/-- Continuity of the hockey-stick profile at `j.val + 1 = l` implies that cut `k = l - 1` also
achieves `gswTotalRSS (expectedCumSqVec n l σTsq σYsq) (l - 1) = 0`. -/
theorem gswTotalRSS_expectedCumSqVec_pred (n l : ℕ) (σTsq σYsq : ℝ) :
    gswTotalRSS (expectedCumSqVec n l σTsq σYsq) (l - 1) = 0 := by
  rw [gswTotalRSS_eq_zero_iff, prefixLineMinRSS_eq_zero_iff, suffixLineMinRSS_eq_zero_iff]
  refine ⟨⟨0, σTsq, fun j hj ↦ ?_⟩, ⟨(l : ℝ) * (σTsq - σYsq), σYsq, fun j hj ↦ ?_⟩⟩
  · rw [expectedCumSqVec_apply_of_le σTsq σYsq (by omega)]; ring
  · rcases le_or_gt (j.val + 1) l with hle | hgt
    · have heqR : (j.val : ℝ) + 1 = (l : ℝ) := by exact_mod_cast (by omega : j.val + 1 = l)
      rw [expectedCumSqVec_apply_of_le σTsq σYsq hle, heqR]; ring
    · rw [expectedCumSqVec_apply_of_lt σTsq σYsq (by omega)]; ring

private lemma not_collinear_expectedCumSqVec_triple {n l : ℕ} {σTsq σYsq : ℝ}
    (hl : 2 ≤ l) (hln : l < n) (hσ : σTsq ≠ σYsq) :
    ¬ ∃ a b : ℝ,
      expectedCumSqVec n l σTsq σYsq ⟨l - 2, by omega⟩ = a + b * (((l - 2 : ℕ) : ℝ) + 1) ∧
      expectedCumSqVec n l σTsq σYsq ⟨l - 1, by omega⟩ = a + b * (((l - 1 : ℕ) : ℝ) + 1) ∧
      expectedCumSqVec n l σTsq σYsq ⟨l, hln⟩ = a + b * ((l : ℝ) + 1) := by
  rintro ⟨a, b, h₀, h₁, h₂⟩
  have hev₀ : expectedCumSqVec n l σTsq σYsq ⟨l - 2, by omega⟩ = ((l : ℝ) - 1) * σTsq := by
    rw [expectedCumSqVec_apply_of_le σTsq σYsq (by dsimp; omega)]
    dsimp; rw [Nat.cast_sub hl]; push_cast; ring
  have hev₁ : expectedCumSqVec n l σTsq σYsq ⟨l - 1, by omega⟩ = (l : ℝ) * σTsq := by
    rw [expectedCumSqVec_apply_of_le σTsq σYsq (by dsimp; omega)]
    dsimp; rw [Nat.cast_sub (by omega : 1 ≤ l)]; push_cast; ring
  have hev₂ : expectedCumSqVec n l σTsq σYsq ⟨l, hln⟩ = (l : ℝ) * σTsq + σYsq := by
    rw [expectedCumSqVec_apply_of_lt σTsq σYsq (j := ⟨l, hln⟩) le_rfl]; dsimp; ring
  rw [hev₀, Nat.cast_sub hl] at h₀; rw [hev₁, Nat.cast_sub (by omega : 1 ≤ l)] at h₁
  rw [hev₂] at h₂; push_cast at h₀ h₁; exact hσ (by linarith)

/-- Strict noiseless break identification: under `2 ≤ l`, `l + 2 ≤ n`, and `σTsq ≠ σYsq`, every
cut `k` with `k ≠ l - 1` and `k ≠ l` has `0 < gswTotalRSS (expectedCumSqVec n l σTsq σYsq) k`. -/
theorem gswTotalRSS_expectedCumSqVec_pos_of_ne {n l k : ℕ} {σTsq σYsq : ℝ}
    (hl : 2 ≤ l) (hln : l + 2 ≤ n) (hσ : σTsq ≠ σYsq) (hk₁ : k ≠ l - 1) (hk₂ : k ≠ l) :
    0 < gswTotalRSS (expectedCumSqVec n l σTsq σYsq) k := by
  have hln' : l < n := Nat.lt_of_succ_lt hln
  refine lt_of_le_of_ne (gswTotalRSS_nonneg _ k) (Ne.symm fun hzero ↦ ?_)
  obtain ⟨hpref, hsuff⟩ := (gswTotalRSS_eq_zero_iff _ k).mp hzero
  rcases (by omega : k ≤ l - 2 ∨ l + 1 ≤ k) with hleft | hright
  · obtain ⟨a, b, hab⟩ := (suffixLineMinRSS_eq_zero_iff _ k).mp hsuff
    exact not_collinear_expectedCumSqVec_triple hl hln' hσ ⟨a, b, hab ⟨l - 2, by omega⟩ hleft,
      hab ⟨l - 1, by omega⟩ (by dsimp; omega), hab ⟨l, hln'⟩ (by dsimp; omega)⟩
  · obtain ⟨a, b, hab⟩ := (prefixLineMinRSS_eq_zero_iff _ k).mp hpref
    exact not_collinear_expectedCumSqVec_triple hl hln' hσ
      ⟨a, b, hab ⟨l - 2, by omega⟩ (by dsimp; omega),
        hab ⟨l - 1, by omega⟩ (by dsimp; omega), hab ⟨l, hln'⟩ (by dsimp; omega)⟩

/-- Noiseless `gswTotalRSS` minimizers: under `2 ≤ l`, `l + 2 ≤ n`, and `σTsq ≠ σYsq`,
`gswTotalRSS (expectedCumSqVec n l σTsq σYsq) k = 0` iff `k = l - 1` or `k = l`. -/
theorem gswTotalRSS_expectedCumSqVec_eq_zero_iff {n l k : ℕ} {σTsq σYsq : ℝ}
    (hl : 2 ≤ l) (hln : l + 2 ≤ n) (hσ : σTsq ≠ σYsq) :
    gswTotalRSS (expectedCumSqVec n l σTsq σYsq) k = 0 ↔ k = l - 1 ∨ k = l :=
  ⟨fun h0 ↦ by
    by_contra hne; push Not at hne
    exact (gswTotalRSS_expectedCumSqVec_pos_of_ne hl hln hσ hne.1 hne.2).ne' h0,
   fun h ↦ h.elim (fun hk ↦ hk ▸ gswTotalRSS_expectedCumSqVec_pred n l σTsq σYsq)
    (fun hk ↦ hk ▸ gswTotalRSS_expectedCumSqVec_self n l σTsq σYsq)⟩

end TwoSegmentRSS

/-! ### Squared-observation quantiles and exact binomial null law -/

section QuantileVarianceTest

/-- Pushforward law `μ.map (fun x ↦ x ^ 2)` of a squared real observation under `μ`. -/
def sqLaw (μ : Measure ℝ) : Measure ℝ := μ.map (fun x : ℝ ↦ x ^ 2)

lemma sqLaw_def (μ : Measure ℝ) : sqLaw μ = μ.map (fun x : ℝ ↦ x ^ 2) := rfl

/-- `sqLaw μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureSqLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (sqLaw μ) := by
  rw [sqLaw_def]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- If `X` has law `μ` under `P`, then `ω ↦ (X ω) ^ 2` has law `sqLaw μ` under `P`. -/
theorem hasLaw_sq {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (hX : HasLaw X μ P) : HasLaw (fun ω ↦ (X ω) ^ 2) (sqLaw μ) P :=
  (hasLaw_map (by fun_prop : AEMeasurable (fun x : ℝ ↦ x ^ 2) μ)).fun_comp hX

/-- Squaring preserves atomlessness: if `μ` has null singletons, so does `sqLaw μ`. -/
theorem noAtoms_sqLaw (μ : Measure ℝ) [NullSingletonClass μ] : NullSingletonClass (sqLaw μ) :=
  ⟨fun y ↦ by
    rw [sqLaw_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton (Real.sqrt y)) (measure_singleton (-Real.sqrt y)))
    have habs : |x| = Real.sqrt y := by rw [← Set.mem_singleton_iff.mp hx, Real.sqrt_sq_eq_abs]
    exact (eq_or_eq_neg_of_abs_eq habs).elim (fun h ↦ Set.mem_union_left _ h)
      (fun h ↦ Set.mem_union_right _ h)⟩

/-- Quadratic scale equivariance of `sqLaw`: `sqLaw (scaleLaw s μ) = scaleLaw (s ^ 2) (sqLaw μ)`. -/
theorem sqLaw_scaleLaw (s : ℝ) (μ : Measure ℝ) :
    sqLaw (scaleLaw s μ) = scaleLaw (s ^ 2) (sqLaw μ) := by
  rw [sqLaw_def, scaleLaw_def, scaleLaw_def, sqLaw_def,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x; simp only [Function.comp_apply]; ring

private lemma quantile_scaleLaw_of_nonneg {c : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (scaleLaw c ν).quantile t = c * ν.quantile t := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [zero_mul]; refine eq_of_forall_ge_iff fun x ↦ ?_
    rw [Measure.quantile_le_iff (scaleLaw 0 ν) ht.1 ht.2, cdf_eq_real, scaleLaw_def,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]; simp only [zero_mul]
    by_cases hx : 0 ≤ x
    · rw [(by ext u; simp [hx] : (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Set.Iic x = Set.univ), probReal_univ]
      exact ⟨fun _ ↦ hx, fun _ ↦ ht.2.le⟩
    · rw [(by ext u; simp [hx] : (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' Set.Iic x = ∅), measureReal_empty]
      exact ⟨fun h ↦ absurd h (not_le.mpr ht.1), fun h ↦ absurd h hx⟩
  · exact eq_of_forall_ge_iff fun x ↦ by
      rw [Measure.quantile_le_iff (scaleLaw c ν) ht.1 ht.2, cdf_scaleLaw_of_pos ν hcpos x,
        ← Measure.quantile_le_iff ν ht.1 ht.2, le_div_iff₀' hcpos]

/-- Lower `α / 2` quantile $q_{\alpha / 2}$ of `sqLaw μ`. -/
def sqLowerQuantile (μ : Measure ℝ) (α : ℝ) : ℝ := (sqLaw μ).quantile (α / 2)

lemma sqLowerQuantile_def (μ : Measure ℝ) (α : ℝ) :
    sqLowerQuantile μ α = (sqLaw μ).quantile (α / 2) := rfl

/-- Upper `1 - α / 2` quantile $q_{1 - \alpha / 2}$ of `sqLaw μ`. -/
def sqUpperQuantile (μ : Measure ℝ) (α : ℝ) : ℝ := (sqLaw μ).quantile (1 - α / 2)

lemma sqUpperQuantile_def (μ : Measure ℝ) (α : ℝ) :
    sqUpperQuantile μ α = (sqLaw μ).quantile (1 - α / 2) := rfl

/-- Nonnegativity of `sqLowerQuantile μ α` for any probability measure `μ` and `α ∈ (0, 1)`. -/
theorem sqLowerQuantile_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : 0 ≤ sqLowerQuantile μ α := by
  have hae : ∀ᵐ y ∂sqLaw μ, y ∈ Set.Ici (0 : ℝ) := by
    rw [ae_iff]; change sqLaw μ (Set.Ici (0 : ℝ))ᶜ = 0
    rw [sqLaw_def, Measure.map_apply (continuous_pow 2).measurable measurableSet_Ici.compl]
    have hempty : (fun x : ℝ ↦ x ^ 2) ⁻¹' (Set.Ici (0 : ℝ))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx (sq_nonneg x)
    rw [hempty, measure_empty]
  exact Set.ordConnected_Ici.quantile_mem hae (by linarith [hα.1]) (by linarith [hα.2])

/-- Ordering `sqLowerQuantile μ α ≤ sqUpperQuantile μ α` for `α ∈ (0, 1)`. -/
theorem sqLowerQuantile_le_sqUpperQuantile (μ : Measure ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    sqLowerQuantile μ α ≤ sqUpperQuantile μ α :=
  Measure.monotoneOn_quantile (sqLaw μ) ⟨by linarith [hα.1], by linarith [hα.2]⟩
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith [hα.2])

/-- Strict ordering `sqLowerQuantile μ α < sqUpperQuantile μ α` for atomless `μ`, `α ∈ (0, 1)`. -/
theorem sqLowerQuantile_lt_sqUpperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    sqLowerQuantile μ α < sqUpperQuantile μ α := by
  let _ : NullSingletonClass (sqLaw μ) := noAtoms_sqLaw μ
  exact Measure.strictMonoOn_quantile_of_noAtoms (sqLaw μ)
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith [hα.2])

/-- Quadratic scale equivariance of `sqLowerQuantile` for `α ∈ (0, 1)`. -/
theorem sqLowerQuantile_scaleLaw (s : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    sqLowerQuantile (scaleLaw s μ) α = s ^ 2 * sqLowerQuantile μ α := by
  rw [sqLowerQuantile_def, sqLowerQuantile_def, sqLaw_scaleLaw]
  exact quantile_scaleLaw_of_nonneg (sqLaw μ) (sq_nonneg s) ⟨by linarith [hα.1], by linarith [hα.2]⟩

/-- Quadratic scale equivariance of `sqUpperQuantile` for `α ∈ (0, 1)`. -/
theorem sqUpperQuantile_scaleLaw (s : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    sqUpperQuantile (scaleLaw s μ) α = s ^ 2 * sqUpperQuantile μ α := by
  rw [sqUpperQuantile_def, sqUpperQuantile_def, sqLaw_scaleLaw]
  exact quantile_scaleLaw_of_nonneg (sqLaw μ) (sq_nonneg s) ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Exact `1 - α` probability mass of `[sqLowerQuantile μ α, sqUpperQuantile μ α]` under `sqLaw μ`
for any atomless probability measure `μ` and `α ∈ (0, 1)`. -/
theorem measureReal_Icc_sqLowerQuantile_sqUpperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (sqLaw μ).real (Set.Icc (sqLowerQuantile μ α) (sqUpperQuantile μ α)) = 1 - α := by
  let _ : NullSingletonClass (sqLaw μ) := noAtoms_sqLaw μ
  rw [measureReal_congr Ioc_ae_eq_Icc.symm,
    Measure.measureReal_Ioc_eq_cdf_sub (sqLaw μ) (sqLowerQuantile_le_sqUpperQuantile μ hα),
    sqUpperQuantile_def, sqLowerQuantile_def,
    Measure.cdf_quantile_of_noAtoms (sqLaw μ) (by linarith [hα.2]) (by linarith [hα.1]),
    Measure.cdf_quantile_of_noAtoms (sqLaw μ) (by linarith [hα.1]) (by linarith [hα.2])]; ring

/-- Exact single-observation coverage `1 - α` for any `X` with atomless probability law `μ` and
`α ∈ (0, 1)`. -/
theorem measureReal_sq_mem_Icc_sqLowerQuantile_sqUpperQuantile {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hX : HasLaw X μ P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | sqLowerQuantile μ α ≤ (X ω) ^ 2 ∧ (X ω) ^ 2 ≤ sqUpperQuantile μ α} = 1 - α := by
  have hsq := hasLaw_sq hX
  have hpre : {ω | sqLowerQuantile μ α ≤ (X ω) ^ 2 ∧ (X ω) ^ 2 ≤ sqUpperQuantile μ α} =
      (fun ω ↦ (X ω) ^ 2) ⁻¹' Set.Icc (sqLowerQuantile μ α) (sqUpperQuantile μ α) := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hsq.aemeasurable measurableSet_Icc,
    hsq.map_eq, measureReal_Icc_sqLowerQuantile_sqUpperQuantile μ hα]

/-- Count of coordinates of `w : Fin m → ℝ` whose squares lie in `[lo, hi]`. -/
def quantileBandCount {m : ℕ} (lo hi : ℝ) (w : Fin m → ℝ) : ℕ :=
  #{j : Fin m | lo ≤ (w j) ^ 2 ∧ (w j) ^ 2 ≤ hi}

lemma quantileBandCount_def {m : ℕ} (lo hi : ℝ) (w : Fin m → ℝ) :
    quantileBandCount lo hi w = #{j : Fin m | lo ≤ (w j) ^ 2 ∧ (w j) ^ 2 ≤ hi} := rfl

/-- Indicator-sum identity for `quantileBandCount`. -/
theorem quantileBandCount_eq_sum_indicator {m : ℕ} (lo hi : ℝ) (w : Fin m → ℝ) :
    quantileBandCount lo hi w =
      ∑ j : Fin m, (Set.Icc lo hi).indicator (1 : ℝ → ℕ) ((w j) ^ 2) := by
  rw [quantileBandCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Set.indicator_apply, Set.mem_Icc]

/-- Upper bound `quantileBandCount lo hi w ≤ m`. -/
theorem quantileBandCount_le {m : ℕ} (lo hi : ℝ) (w : Fin m → ℝ) :
    quantileBandCount lo hi w ≤ m := by
  rw [quantileBandCount_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `quantileBandCount lo hi` is Borel measurable from `Fin m → ℝ` to `ℕ`. -/
@[fun_prop]
theorem measurable_quantileBandCount {m : ℕ} (lo hi : ℝ) :
    Measurable (quantileBandCount lo hi : (Fin m → ℝ) → ℕ) := by
  rw [funext (quantileBandCount_eq_sum_indicator lo hi)]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_one.indicator measurableSet_Icc).comp
      ((continuous_pow 2).measurable.comp (measurable_pi_apply j))

/-- Gajda–Sikora–Wyłomańska post-break squared-quantile band count $B$ on `X_l, …, X_{n-1}`. -/
def gswQuantileStat {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ) (x : Fin n → ℝ) : ℕ :=
  quantileBandCount (sqLowerQuantile μ α) (sqUpperQuantile μ α) (postBreakSample l hl x)

lemma gswQuantileStat_def {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ) (x : Fin n → ℝ) :
    gswQuantileStat l hl μ α x =
      quantileBandCount (sqLowerQuantile μ α) (sqUpperQuantile μ α) (postBreakSample l hl x) := rfl

/-- Upper bound `gswQuantileStat l hl μ α x ≤ n - l`. -/
theorem gswQuantileStat_le {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ) (x : Fin n → ℝ) :
    gswQuantileStat l hl μ α x ≤ n - l := quantileBandCount_le _ _ _

/-- `gswQuantileStat l hl μ α` is Borel measurable from `Fin n → ℝ` to `ℕ`. -/
@[fun_prop]
theorem measurable_gswQuantileStat {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ) (α : ℝ) :
    Measurable (gswQuantileStat l hl μ α : (Fin n → ℝ) → ℕ) :=
  (measurable_quantileBandCount _ _).comp (measurable_postBreakSample l hl)

/-- Scale invariance of `gswQuantileStat` under nonzero simultaneous rescaling for `α ∈ (0, 1)`. -/
theorem gswQuantileStat_scaleLaw {n : ℕ} (l : ℕ) (hl : l ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {s : ℝ} (hs : s ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : Fin n → ℝ) :
    gswQuantileStat l hl (scaleLaw s μ) α (fun i ↦ s * x i) = gswQuantileStat l hl μ α x := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  rw [gswQuantileStat_def, gswQuantileStat_def, quantileBandCount_def, quantileBandCount_def,
    sqLowerQuantile_scaleLaw s μ hα, sqUpperQuantile_scaleLaw s μ hα]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [postBreakSample_apply, mul_pow, mul_le_mul_iff_right₀ hs2]

/-- General i.i.d. binomial law for `quantileBandCount` on `IsHomogeneousSample W ν P`. -/
theorem IsHomogeneousSample.hasLaw_quantileBandCount_Icc {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {W : Fin m → Ω → ℝ} {ν : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure ν]
    (hW : IsHomogeneousSample W ν P) (lo hi : ℝ) :
    HasLaw (fun ω ↦ quantileBandCount lo hi (W · ω))
      (ProbabilityTheory.binomial m ⟨(sqLaw ν).real (Set.Icc lo hi),
        measureReal_nonneg, measureReal_le_one⟩) P := by
  let S : Set ℝ := Set.Icc lo hi
  let p : unitInterval := ⟨(sqLaw ν).real S, measureReal_nonneg, measureReal_le_one⟩
  have hY_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ (W j ω) ^ 2) P :=
    hW.iIndepFun.comp (fun _ ↦ fun u : ℝ ↦ u ^ 2) (fun _ ↦ (continuous_pow 2).measurable)
  have hZ_indep := hY_indep.comp (fun _ ↦ S.indicator (1 : ℝ → ℕ))
    (fun _ ↦ measurable_one.indicator measurableSet_Icc)
  have hZ_law : ∀ j : Fin m,
      HasLaw (fun ω ↦ S.indicator (1 : ℝ → ℕ) ((W j ω) ^ 2)) Ber((1 : ℕ), 0, p) P := fun j ↦
    (hasLaw_indicator_one_bernoulliMeasure (P := sqLaw ν)
      measurableSet_Icc.nullMeasurableSet).comp (hasLaw_sq (hW.hasLaw j))
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hZ_indep hZ_law
  rw [Fintype.card_fin] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun ω ↦
    quantileBandCount_eq_sum_indicator lo hi (W · ω))

/-- General two-regime binomial law of `gswQuantileStat` under `IsTwoRegimeSample X l μT μY P`. -/
theorem IsTwoRegimeSample.hasLaw_gswQuantileStat {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hl : l ≤ n := h.le_length) (μ : Measure ℝ) (α : ℝ) :
    HasLaw (fun ω ↦ gswQuantileStat l hl μ α (X · ω))
      (ProbabilityTheory.binomial (n - l)
        ⟨(sqLaw μY).real (Set.Icc (sqLowerQuantile μ α) (sqUpperQuantile μ α)),
          measureReal_nonneg, measureReal_le_one⟩) P :=
  (isHomogeneousSample_postBreakSample h hl).hasLaw_quantileBandCount_Icc
    (sqLowerQuantile μ α) (sqUpperQuantile μ α)

/-- Exact $\mathrm{Binomial}(n - l, 1 - \alpha)$ null law of `gswQuantileStat` under a homogeneous
sample `IsHomogeneousSample X μ P` with atomless probability law `μ`, `l ≤ n`, and `α ∈ (0, 1)`. -/
theorem IsHomogeneousSample.hasLaw_gswQuantileStat {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h : IsHomogeneousSample X μ P) {l : ℕ} (hl : l ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasLaw (fun ω ↦ gswQuantileStat l hl μ α (X · ω))
      (ProbabilityTheory.binomial (n - l) ⟨1 - α, by linarith [hα.2], by linarith [hα.1]⟩) P := by
  have hgen := (h.isTwoRegimeSample hl).hasLaw_gswQuantileStat hl μ α
  have hp : (⟨(sqLaw μ).real (Set.Icc (sqLowerQuantile μ α) (sqUpperQuantile μ α)),
      measureReal_nonneg, measureReal_le_one⟩ : unitInterval) =
      ⟨1 - α, by linarith [hα.2], by linarith [hα.1]⟩ :=
    Subtype.ext (measureReal_Icc_sqLowerQuantile_sqUpperQuantile μ hα)
  rwa [hp] at hgen

/-- Exact $\mathrm{Binomial}(n - l, 1 - \alpha)$ null law of `gswQuantileStat` under
`IsTwoRegimeSample X l μT μY P` when `∀ u, cdf μT u = cdf μY u` and `μT` is atomless. -/
theorem IsTwoRegimeSample.hasLaw_gswQuantileStat_of_forall_cdf_eq {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [NullSingletonClass μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hl : l ≤ n := h.le_length)
    (hcdf : ∀ u : ℝ, cdf μT u = cdf μY u) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasLaw (fun ω ↦ gswQuantileStat l hl μT α (X · ω))
      (ProbabilityTheory.binomial (n - l) ⟨1 - α, by linarith [hα.2], by linarith [hα.1]⟩) P :=
  (h.isHomogeneousSample_of_forall_cdf_eq hcdf).hasLaw_gswQuantileStat hl hα

end QuantileVarianceTest

end Papers.arxiv_1605_08667
