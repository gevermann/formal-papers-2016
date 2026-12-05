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

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Distributions.Stable.SecondMoment

/-!
# Single-Change-Point Two-Regime Model and Cumulative Median-Deviation Process

This module formalizes the probabilistic single-change-point time-series model, scale-parameter
distribution families, the cumulative absolute deviation process about the sample median, the
population-centered hockey-stick expectation identity, and Gaussian and Lévy $\alpha$-stable
regularity bridges for `arXiv:1605.08667v1` (*Structural break detection method based on the
Adaptive Regression Splines technique*, by Daniel Kucharczyk, Agnieszka Wyłomańska, and Radosław
Zimroz).

Given a finite sample $X = (X_0, \ldots, X_{n-1})$ of independent real random variables and a
change-point index $l \le n$, the pre-break observations ($i < l$) share a common marginal law
$\mu_T$ with cumulative distribution function $G$, while the post-break observations ($i \ge l$)
share a common marginal law $\mu_Y$ with cumulative distribution function $H$. The diagnostic
process
$$V_j = \sum_{i < j} |X_i - \tilde{X}|, \qquad 0 \le j \le n,$$
accumulates absolute deviations around the central order-statistic sample median $\tilde{X}$. It is
translation invariant, positively and negatively scale equivariant with factor $|s|$, measurable,
and $L^1$-integrable whenever $\mu_T$ and $\mu_Y$ have finite first absolute moments—including
heavy-tailed non-Gaussian Lévy $\alpha$-stable regimes with $\alpha \in (1, 2)$ whose second
moments diverge.

## Main declarations

- **Two-regime time-series model and product-space realization**:
  `Papers.arxiv_1605_08667.IsTwoRegimeSample`, `isTwoRegimeSample_iff`,
  `twoRegimeRegimeLaw`, `twoRegimeProductLaw`, `isTwoRegimeSample_twoRegimeProductLaw`,
  `IsTwoRegimeSample.hasLaw_twoRegimeProductLaw`.
- **Homogeneous null hypothesis and pre/post-break splitting**:
  `Papers.arxiv_1605_08667.IsHomogeneousSample`, `cdf_eq_cdf_iff`, `forall_cdf_eq_iff`,
  `IsTwoRegimeSample.isHomogeneousSample_of_eq`, `preBreakSample`, `postBreakSample`,
  `append_preBreakSample_postBreakSample`, `hasLaw_preBreakSample_prod_postBreakSample`,
  `indepFun_preBreakSample_postBreakSample`, `isHomogeneousSample_preBreakSample`,
  `isHomogeneousSample_postBreakSample`.
- **Scale-parameter distribution family**:
  `Papers.arxiv_1605_08667.scaleLaw`, `noAtoms_scaleLaw`, `cdf_scaleLaw_of_pos`,
  `cdf_scaleLaw_inv_of_pos`.
- **Population-centered cumulative absolute deviation and hockey-stick expectation**:
  `Papers.arxiv_1605_08667.cumAbsDevCenter`,
  `IsTwoRegimeSample.integral_cumAbsDevCenter_of_le_break`,
  `IsTwoRegimeSample.integral_cumAbsDevCenter_of_break_le`,
  `IsTwoRegimeSample.integral_cumAbsDevCenter_eq_hockeyStick`,
  `IsHomogeneousSample.integral_cumAbsDevCenter`.
- **Cumulative absolute deviation about the sample median**:
  `Papers.arxiv_1605_08667.cumAbsDevMedian`, `cumAbsDevMedian_add_const`,
  `cumAbsDevMedian_const_mul`, `measurable_cumAbsDevMedian`, `abs_sub_centralSampleMedian_le`,
  `IsTwoRegimeSample.integrable_cumAbsDevMedian`.
- **Gaussian and Lévy $\alpha$-stable regularity bridges and heavy-tailed benchmark**:
  `Papers.arxiv_1605_08667.noAtoms_stableMeasure_of_pos`,
  `integrable_id_stableMeasure_of_one_lt`, `noAtoms_gaussianReal_of_pos`,
  `integrable_id_gaussianReal`, `levyStable_break_benchmark_1800_800`.

## Source correspondence

From `kucharczyk_wylomanska_zimroz.tex` (`arXiv:1605.08667v1`):

- Section 1, `\label{eq:general}` (lines 218–226): `IsTwoRegimeSample`, `twoRegimeRegimeLaw`,
  `twoRegimeProductLaw`, `isTwoRegimeSample_twoRegimeProductLaw`, `IsHomogeneousSample`,
  `preBreakSample`, `postBreakSample`, `hasLaw_preBreakSample_prod_postBreakSample`.
- Section 2.1, `\label{sec:scaleBased}`, `\label{eq:NewStats}`, `\label{eq:basicMarsModel}`,
  `\label{eq:ansariStats}` (lines 243–265): `cumAbsDevMedian`, `cumAbsDevCenter`,
  `IsTwoRegimeSample.integral_cumAbsDevCenter_eq_hockeyStick`, `cdf_eq_cdf_iff`,
  `cdf_scaleLaw_inv_of_pos`, `append_preBreakSample_postBreakSample`.
- Section 2.3 (lines 360–372): `scaleLaw`, `cdf_scaleLaw_of_pos`, `noAtoms_scaleLaw`,
  `cumAbsDevMedian_const_mul`.
- Section 1 (line 240) and Section 3, `\label{sec:simulations}` (lines 374–410):
  `noAtoms_stableMeasure_of_pos`, `integrable_id_stableMeasure_of_one_lt`,
  `noAtoms_gaussianReal_of_pos`, `IsTwoRegimeSample.integrable_cumAbsDevMedian`,
  `levyStable_break_benchmark_1800_800`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1605_08667

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Single-change-point two-regime time-series model -/

section TwoRegimeModel

/-- Single-change-point two-regime time-series property for a finite family `X : Fin n → Ω → ℝ`
of real random variables under measure `P`: the change-point index satisfies `l ≤ n`, the
coordinates `X_0, …, X_{n-1}` are mutually independent under `P`, every pre-break coordinate
(`i.val < l`, corresponding to the first `l` observations `1 ≤ i ≤ l` in 1-based indexing) has
marginal law `μT`, and every post-break coordinate (`l ≤ i.val`, corresponding to the remaining
`n - l` observations `l < i ≤ n`) has marginal law `μY`. -/
def IsTwoRegimeSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (l : ℕ) (μT μY : Measure ℝ) (P : Measure Ω) : Prop :=
  l ≤ n ∧ iIndepFun X P ∧
    (∀ i : Fin n, i.val < l → HasLaw (X i) μT P) ∧
    (∀ i : Fin n, l ≤ i.val → HasLaw (X i) μY P)

/-- Unfolding lemma for `Papers.arxiv_1605_08667.IsTwoRegimeSample`. -/
lemma isTwoRegimeSample_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (l : ℕ) (μT μY : Measure ℝ) (P : Measure Ω) :
    IsTwoRegimeSample X l μT μY P ↔
      l ≤ n ∧ iIndepFun X P ∧
        (∀ i : Fin n, i.val < l → HasLaw (X i) μT P) ∧
        (∀ i : Fin n, l ≤ i.val → HasLaw (X i) μY P) :=
  Iff.rfl

@[simp, grind =]
theorem isTwoRegimeSample_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω} :
    IsTwoRegimeSample X l μT μY P ↔
      l ≤ n ∧ iIndepFun X P ∧
        (∀ i : Fin n, i.val < l → HasLaw (X i) μT P) ∧
        (∀ i : Fin n, l ≤ i.val → HasLaw (X i) μY P) :=
  Iff.rfl

/-- Change-point bound `l ≤ n` extracted from `IsTwoRegimeSample`. -/
theorem IsTwoRegimeSample.le_length {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) : l ≤ n :=
  h.1

/-- Mutual independence of the observations extracted from `IsTwoRegimeSample`. -/
theorem IsTwoRegimeSample.iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) : ProbabilityTheory.iIndepFun X P :=
  h.2.1

/-- Pre-break marginal law `HasLaw (X i) μT P` for `i.val < l`. -/
theorem IsTwoRegimeSample.hasLaw_of_lt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (i : Fin n) (hi : i.val < l) :
    HasLaw (X i) μT P :=
  h.2.2.1 i hi

/-- Post-break marginal law `HasLaw (X i) μY P` for `l ≤ i.val`. -/
theorem IsTwoRegimeSample.hasLaw_of_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (i : Fin n) (hi : l ≤ i.val) :
    HasLaw (X i) μY P :=
  h.2.2.2 i hi

/-- Every coordinate of a two-regime sample is `P`-almost-everywhere measurable. -/
theorem IsTwoRegimeSample.aemeasurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (i : Fin n) :
    AEMeasurable (X i) P := by
  rcases lt_or_ge i.val l with hi | hi
  · exact (h.hasLaw_of_lt i hi).aemeasurable
  · exact (h.hasLaw_of_le i hi).aemeasurable

/-- Any measure `P` supporting a `IsTwoRegimeSample` is automatically a probability measure. -/
theorem IsTwoRegimeSample.isProbabilityMeasure {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) : IsProbabilityMeasure P :=
  h.iIndepFun.isProbabilityMeasure

/-- Coordinate marginal family assigning `μT` to pre-break indices `i.val < l` and `μY` to
post-break indices `l ≤ i.val`. -/
def twoRegimeRegimeLaw {n : ℕ} (l : ℕ) (μT μY : Measure ℝ) (i : Fin n) : Measure ℝ :=
  if i.val < l then μT else μY

/-- Unfolding lemma for `Papers.arxiv_1605_08667.twoRegimeRegimeLaw`. -/
lemma twoRegimeRegimeLaw_def {n : ℕ} (l : ℕ) (μT μY : Measure ℝ) (i : Fin n) :
    twoRegimeRegimeLaw l μT μY i = if i.val < l then μT else μY :=
  rfl

@[simp, grind =]
lemma twoRegimeRegimeLaw_of_lt {n : ℕ} {l : ℕ} (μT μY : Measure ℝ) {i : Fin n} (hi : i.val < l) :
    twoRegimeRegimeLaw l μT μY i = μT :=
  ite_eq_left hi

@[simp, grind =]
lemma twoRegimeRegimeLaw_of_le {n : ℕ} {l : ℕ} (μT μY : Measure ℝ) {i : Fin n} (hi : l ≤ i.val) :
    twoRegimeRegimeLaw l μT μY i = μY :=
  ite_eq_right (not_lt.mpr hi)

/-- Unified coordinate marginal law `HasLaw (X i) (twoRegimeRegimeLaw l μT μY i) P` at every
index `i : Fin n`. -/
theorem IsTwoRegimeSample.hasLaw_twoRegimeRegimeLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (i : Fin n) :
    HasLaw (X i) (twoRegimeRegimeLaw l μT μY i) P := by
  rcases lt_or_ge i.val l with hi | hi
  · simpa [twoRegimeRegimeLaw_of_lt μT μY hi] using h.hasLaw_of_lt i hi
  · simpa [twoRegimeRegimeLaw_of_le μT μY hi] using h.hasLaw_of_le i hi

/-- Each coordinate marginal of `twoRegimeRegimeLaw` is a probability measure whenever `μT` and
`μY` are probability measures. -/
instance instIsProbabilityMeasureTwoRegimeRegimeLaw {n : ℕ} (l : ℕ) (μT μY : Measure ℝ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] (i : Fin n) :
    IsProbabilityMeasure (twoRegimeRegimeLaw l μT μY i) := by
  rw [twoRegimeRegimeLaw_def]
  split_ifs <;> infer_instance

/-- Canonical product measure on `Fin n → ℝ` realizing independent draws from `μT` on `{i | i < l}`
and from `μY` on `{i | l ≤ i}`. -/
def twoRegimeProductLaw (n l : ℕ) (μT μY : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (twoRegimeRegimeLaw l μT μY)

/-- Unfolding lemma for `Papers.arxiv_1605_08667.twoRegimeProductLaw`. -/
lemma twoRegimeProductLaw_def (n l : ℕ) (μT μY : Measure ℝ) :
    twoRegimeProductLaw n l μT μY = Measure.pi (twoRegimeRegimeLaw l μT μY) :=
  rfl

/-- `twoRegimeProductLaw n l μT μY` is a probability measure whenever `μT` and `μY` are
probability measures. -/
instance instIsProbabilityMeasureTwoRegimeProductLaw (n l : ℕ) (μT μY : Measure ℝ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] :
    IsProbabilityMeasure (twoRegimeProductLaw n l μT μY) := by
  rw [twoRegimeProductLaw_def]
  infer_instance

/-- Coordinate projections on `(Fin n → ℝ, twoRegimeProductLaw n l μT μY)` canonically satisfy
`IsTwoRegimeSample` whenever `l ≤ n` and `μT, μY` are probability measures. -/
theorem isTwoRegimeSample_twoRegimeProductLaw {n l : ℕ} (hl : l ≤ n)
    (μT μY : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] :
    IsTwoRegimeSample (fun i (x : Fin n → ℝ) ↦ x i) l μT μY
      (twoRegimeProductLaw n l μT μY) := by
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [twoRegimeProductLaw_def]
    exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  · intro i hi
    have hLaw : HasLaw (fun x : Fin n → ℝ ↦ x i) (twoRegimeRegimeLaw l μT μY i)
        (twoRegimeProductLaw n l μT μY) := by
      rw [twoRegimeProductLaw_def]
      exact (MeasureTheory.measurePreserving_eval (twoRegimeRegimeLaw l μT μY) i).hasLaw
    rwa [twoRegimeRegimeLaw_of_lt μT μY hi] at hLaw
  · intro i hi
    have hLaw : HasLaw (fun x : Fin n → ℝ ↦ x i) (twoRegimeRegimeLaw l μT μY i)
        (twoRegimeProductLaw n l μT μY) := by
      rw [twoRegimeProductLaw_def]
      exact (MeasureTheory.measurePreserving_eval (twoRegimeRegimeLaw l μT μY) i).hasLaw
    rwa [twoRegimeRegimeLaw_of_le μT μY hi] at hLaw

/-- For any two-regime sample `X`, the joint trajectory map `ω ↦ (fun i ↦ X i ω)` has pushforward
law `twoRegimeProductLaw n l μT μY`. -/
theorem IsTwoRegimeSample.hasLaw_twoRegimeProductLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) :
    HasLaw (fun ω i ↦ X i ω) (twoRegimeProductLaw n l μT μY) P := by
  rw [twoRegimeProductLaw_def]
  exact h.iIndepFun.hasLaw_pi h.hasLaw_twoRegimeRegimeLaw

/-- Homogeneous i.i.d. null model (`G ≡ H`): the coordinates `X_0, …, X_{n-1}` are mutually
independent under `P` and share a single common marginal law `μ`. -/
def IsHomogeneousSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (μ : Measure ℝ) (P : Measure Ω) : Prop :=
  iIndepFun X P ∧ ∀ i : Fin n, HasLaw (X i) μ P

/-- Unfolding lemma for `Papers.arxiv_1605_08667.IsHomogeneousSample`. -/
lemma isHomogeneousSample_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Fin n → Ω → ℝ) (μ : Measure ℝ) (P : Measure Ω) :
    IsHomogeneousSample X μ P ↔ iIndepFun X P ∧ ∀ i : Fin n, HasLaw (X i) μ P :=
  Iff.rfl

@[simp, grind =]
theorem isHomogeneousSample_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} :
    IsHomogeneousSample X μ P ↔ iIndepFun X P ∧ ∀ i : Fin n, HasLaw (X i) μ P :=
  Iff.rfl

/-- Mutual independence extracted from `IsHomogeneousSample`. -/
theorem IsHomogeneousSample.iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (h : IsHomogeneousSample X μ P) : ProbabilityTheory.iIndepFun X P :=
  h.1

/-- Common marginal law at coordinate `i` extracted from `IsHomogeneousSample`. -/
theorem IsHomogeneousSample.hasLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (h : IsHomogeneousSample X μ P) (i : Fin n) : HasLaw (X i) μ P :=
  h.2 i

/-- Every coordinate of a homogeneous sample is `P`-almost-everywhere measurable. -/
theorem IsHomogeneousSample.aemeasurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (h : IsHomogeneousSample X μ P) (i : Fin n) : AEMeasurable (X i) P :=
  (h.hasLaw i).aemeasurable

/-- Every homogeneous sample of length `n` is a degenerate two-regime sample with equal regime laws
at any cut index `l ≤ n`. -/
theorem IsHomogeneousSample.isTwoRegimeSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω}
    (h : IsHomogeneousSample X μ P) {l : ℕ} (hl : l ≤ n) :
    IsTwoRegimeSample X l μ μ P :=
  ⟨hl, h.iIndepFun, fun i _ ↦ h.hasLaw i, fun i _ ↦ h.hasLaw i⟩

/-- Equality of real probability laws is equivalent to equality of their Stieltjes cumulative
distribution functions (`G = H ↔ μT = μY`). -/
theorem cdf_eq_cdf_iff (μT μY : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] :
    cdf μT = cdf μY ↔ μT = μY :=
  Measure.cdf_eq_iff μT μY

/-- Pointwise equality of cumulative distribution functions `∀ u, G(u) = H(u)` is equivalent to
equality of the underlying probability measures `μT = μY`. -/
theorem forall_cdf_eq_iff (μT μY : Measure ℝ) [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] :
    (∀ u : ℝ, cdf μT u = cdf μY u) ↔ μT = μY :=
  ⟨fun h ↦ (Measure.cdf_eq_iff μT μY).mp (StieltjesFunction.ext h), fun h u ↦ by rw [h]⟩

/-- Under equal regime laws `μT = μY`, a two-regime sample reduces to a homogeneous i.i.d. sample
with common law `μT`. -/
theorem IsTwoRegimeSample.isHomogeneousSample_of_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hμ : μT = μY) :
    IsHomogeneousSample X μT P := by
  refine ⟨h.iIndepFun, fun i ↦ ?_⟩
  rcases lt_or_ge i.val l with hi | hi
  · exact h.hasLaw_of_lt i hi
  · exact hμ ▸ h.hasLaw_of_le i hi

/-- Under the null hypothesis `G ≡ H` (`∀ u, cdf μT u = cdf μY u`) for probability measures
`μT, μY`, a two-regime sample reduces to a homogeneous i.i.d. sample. -/
theorem IsTwoRegimeSample.isHomogeneousSample_of_forall_cdf_eq {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hcdf : ∀ u : ℝ, cdf μT u = cdf μY u) :
    IsHomogeneousSample X μT P :=
  h.isHomogeneousSample_of_eq ((forall_cdf_eq_iff μT μY).mp hcdf)

/-- Boundary specialization `l = 0`: when no pre-break observations are present, all coordinates
follow `μY`. -/
theorem IsTwoRegimeSample.isHomogeneousSample_of_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : l = 0) :
    IsHomogeneousSample X μY P := by
  subst l
  exact ⟨h.iIndepFun, fun i ↦ h.hasLaw_of_le i (Nat.zero_le i.val)⟩

/-- Boundary specialization `l = n`: when the break occurs at the end of the sample, all
coordinates follow `μT`. -/
theorem IsTwoRegimeSample.isHomogeneousSample_of_eq_length {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : l = n) :
    IsHomogeneousSample X μT P := by
  subst l
  exact ⟨h.iIndepFun, fun i ↦ h.hasLaw_of_lt i i.isLt⟩

/-- Pre-break subsample `(x_0, …, x_{l-1}) : Fin l → ℝ` of a trajectory `x : Fin n → ℝ` split at
`l ≤ n`. -/
def preBreakSample {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) : Fin l → ℝ :=
  fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hl⟩

/-- Unfolding lemma for `Papers.arxiv_1605_08667.preBreakSample`. -/
lemma preBreakSample_def {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) :
    preBreakSample l hl x = fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hl⟩ :=
  rfl

@[simp, grind =]
lemma preBreakSample_apply {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) (i : Fin l) :
    preBreakSample l hl x i = x ⟨i.val, lt_of_lt_of_le i.isLt hl⟩ :=
  rfl

/-- `preBreakSample l hl` is Borel measurable from `Fin n → ℝ` to `Fin l → ℝ`. -/
@[fun_prop]
theorem measurable_preBreakSample {n : ℕ} (l : ℕ) (hl : l ≤ n) :
    Measurable (preBreakSample l hl) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hl⟩ : Fin n)

/-- Post-break subsample `(x_l, …, x_{n-1}) : Fin (n - l) → ℝ` of a trajectory `x : Fin n → ℝ`
split at `l ≤ n`. -/
def postBreakSample {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) : Fin (n - l) → ℝ :=
  fun j ↦ x ⟨l + j.val, by omega⟩

/-- Unfolding lemma for `Papers.arxiv_1605_08667.postBreakSample`. -/
lemma postBreakSample_def {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) :
    postBreakSample l hl x = fun j ↦ x ⟨l + j.val, by omega⟩ :=
  rfl

@[simp, grind =]
lemma postBreakSample_apply {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) (j : Fin (n - l)) :
    postBreakSample l hl x j = x ⟨l + j.val, by omega⟩ :=
  rfl

/-- `postBreakSample l hl` is Borel measurable from `Fin n → ℝ` to `Fin (n - l) → ℝ`. -/
@[fun_prop]
theorem measurable_postBreakSample {n : ℕ} (l : ℕ) (hl : l ≤ n) :
    Measurable (postBreakSample l hl) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨l + j.val, by omega⟩ : Fin n)

/-- Concatenating `preBreakSample l hl x` and `postBreakSample l hl x` via `Fin.append` recovers
the original sample `x : Fin n → ℝ` up to the canonical index cast `l + (n - l) = n`. -/
theorem append_preBreakSample_postBreakSample {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) :
    Fin.append (preBreakSample l hl x) (postBreakSample l hl x) ∘
      Fin.cast (Nat.add_sub_of_le hl).symm = x := by
  ext i
  simp only [Function.comp_apply]
  set k : Fin (l + (n - l)) := Fin.cast (Nat.add_sub_of_le hl).symm i with hk
  have hi : i = Fin.cast (Nat.add_sub_of_le hl) k := by simp [hk]
  rw [hi]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · simp only [Fin.append_left, preBreakSample_apply]
    congr 1
  · simp only [Fin.append_right, postBreakSample_apply]
    congr 1

@[simp, grind =]
lemma append_preBreakSample_postBreakSample_apply {n : ℕ} (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ)
    (i : Fin n) :
    Fin.append (preBreakSample l hl x) (postBreakSample l hl x)
      (Fin.cast (Nat.add_sub_of_le hl).symm i) = x i :=
  congrFun (append_preBreakSample_postBreakSample l hl x) i

/-- Under `IsTwoRegimeSample X l μT μY P`, the pre-break coordinates form a homogeneous i.i.d.
sample of length `l` with marginal law `μT`. -/
theorem isHomogeneousSample_preBreakSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : l ≤ n := h.le_length) :
    IsHomogeneousSample (fun i ω ↦ preBreakSample l hl (X · ω) i) μT P := by
  have hinj : Function.Injective (fun i : Fin l ↦ (⟨i.val, lt_of_lt_of_le i.isLt hl⟩ : Fin n)) :=
    fun i₁ i₂ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)
  exact ⟨h.iIndepFun.precomp hinj, fun i ↦ h.hasLaw_of_lt ⟨i.val, lt_of_lt_of_le i.isLt hl⟩ i.isLt⟩

/-- Under `IsTwoRegimeSample X l μT μY P`, the post-break coordinates form a homogeneous i.i.d.
sample of length `n - l` with marginal law `μY`. -/
theorem isHomogeneousSample_postBreakSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : l ≤ n := h.le_length) :
    IsHomogeneousSample (fun j ω ↦ postBreakSample l hl (X · ω) j) μY P := by
  have hinj : Function.Injective (fun j : Fin (n - l) ↦ (⟨l + j.val, by omega⟩ : Fin n)) :=
    fun j₁ j₂ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)
  exact ⟨h.iIndepFun.precomp hinj,
    fun j ↦ h.hasLaw_of_le ⟨l + j.val, by omega⟩ (Nat.le_add_right l j.val)⟩

/-- Under `IsTwoRegimeSample X l μT μY P`, the pre-break vector `preBreakSample l hl (X · ω)` and
the post-break vector `postBreakSample l hl (X · ω)` are stochastically independent. -/
theorem indepFun_preBreakSample_postBreakSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : l ≤ n := h.le_length) :
    IndepFun (fun ω ↦ preBreakSample l hl (X · ω))
      (fun ω ↦ postBreakSample l hl (X · ω)) P := by
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val < l
  let T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ l ≤ k.val
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro k hkS hkT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hkS hkT
    omega
  have hind := h.iIndepFun.indepFun_finset₀ S T hdisj h.aemeasurable
  let φ₁ : (S → ℝ) → (Fin l → ℝ) := fun u i ↦
    u ⟨⟨i.val, lt_of_lt_of_le i.isLt hl⟩, by simp [S, i.isLt]⟩
  let φ₂ : (T → ℝ) → (Fin (n - l) → ℝ) := fun v j ↦
    v ⟨⟨l + j.val, by omega⟩, by simp [T]⟩
  have hφ₁ : Measurable φ₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hind.comp hφ₁ hφ₂

/-- Under `IsTwoRegimeSample X l μT μY P`, the pair `(preBreakSample, postBreakSample)` has joint
product law `(Measure.pi fun _ : Fin l ↦ μT).prod (Measure.pi fun _ : Fin (n - l) ↦ μY)`. -/
theorem hasLaw_preBreakSample_prod_postBreakSample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hl : l ≤ n := h.le_length) :
    HasLaw (fun ω ↦ (preBreakSample l hl (X · ω), postBreakSample l hl (X · ω)))
      ((Measure.pi fun _ : Fin l ↦ μT).prod (Measure.pi fun _ : Fin (n - l) ↦ μY)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hpre := isHomogeneousSample_preBreakSample h hl
  have hpost := isHomogeneousSample_postBreakSample h hl
  have hLawPre : HasLaw (fun ω ↦ preBreakSample l hl (X · ω)) (Measure.pi fun _ : Fin l ↦ μT) P :=
    hpre.iIndepFun.hasLaw_pi hpre.hasLaw
  have hLawPost :
      HasLaw (fun ω ↦ postBreakSample l hl (X · ω)) (Measure.pi fun _ : Fin (n - l) ↦ μY) P :=
    hpost.iIndepFun.hasLaw_pi hpost.hasLaw
  exact (indepFun_preBreakSample_postBreakSample h hl).hasLaw_prod hLawPre hLawPost

end TwoRegimeModel

/-! ### Scale-parameter distribution family -/

section ScaleLaw

/-- Pushforward law `μ.map (fun x ↦ s * x)` obtained by rescaling a real distribution `μ` by scale
parameter `s : ℝ`. -/
def scaleLaw (s : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.map (fun x ↦ s * x)

/-- Unfolding lemma for `Papers.arxiv_1605_08667.scaleLaw`. -/
lemma scaleLaw_def (s : ℝ) (μ : Measure ℝ) :
    scaleLaw s μ = μ.map (fun x ↦ s * x) :=
  rfl

@[simp, grind =]
lemma scaleLaw_one (μ : Measure ℝ) : scaleLaw 1 μ = μ := by
  simp [scaleLaw_def]

/-- Multiplicative composition of `scaleLaw`: rescaling by `s₂` and then by `s₁` coincides with
rescaling by `s₁ * s₂`. -/
theorem scaleLaw_mul (s₁ s₂ : ℝ) (μ : Measure ℝ) :
    scaleLaw (s₁ * s₂) μ = scaleLaw s₁ (scaleLaw s₂ μ) := by
  rw [scaleLaw_def, scaleLaw_def, scaleLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x; simp only [Function.comp_apply]; ring

/-- `scaleLaw s μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureScaleLaw (s : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (scaleLaw s μ) := by
  rw [scaleLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- If `X` has law `μ` under `P`, then `s * X` has law `scaleLaw s μ` under `P`. -/
theorem hasLaw_scaleLaw {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure ℝ} {P : Measure Ω} (hX : HasLaw X μ P) (s : ℝ) :
    HasLaw (fun ω ↦ s * X ω) (scaleLaw s μ) P :=
  (hasLaw_map (by fun_prop : AEMeasurable (fun x : ℝ ↦ s * x) μ)).fun_comp hX

/-- Nonzero rescaling preserves atomlessness (`NullSingletonClass`). -/
theorem noAtoms_scaleLaw {s : ℝ} (μ : Measure ℝ) [NullSingletonClass μ] (hs : s ≠ 0) :
    NullSingletonClass (scaleLaw s μ) := by
  refine ⟨fun y ↦ ?_⟩
  rw [scaleLaw_def, Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  have hpre : (fun x : ℝ ↦ s * x) ⁻¹' {y} = {y / s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, mul_div_cancel_left₀ x hs],
      fun h ↦ by rw [h, mul_div_cancel₀ y hs]⟩
  rw [hpre, measure_singleton]

/-- Scale-parameter cumulative distribution identity $F(x; s) = F(x / s; 1)$: for a probability
measure `μ` and strictly positive scale `0 < s`, `cdf (scaleLaw s μ) x = cdf μ (x / s)`. -/
theorem cdf_scaleLaw_of_pos {s : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : 0 < s)
    (x : ℝ) :
    cdf (scaleLaw s μ) x = cdf μ (x / s) := by
  rw [cdf_eq_real, cdf_eq_real, scaleLaw_def,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hs]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Inverse-scale parameterization $G(u) = F(\theta u)$ used in two-sample scale-shift testing:
for `0 < θ`, `scaleLaw θ⁻¹ μ` has cumulative distribution function `u ↦ cdf μ (θ * u)`. -/
theorem cdf_scaleLaw_inv_of_pos {θ : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (u : ℝ) :
    cdf (scaleLaw θ⁻¹ μ) u = cdf μ (θ * u) := by
  rw [cdf_scaleLaw_of_pos μ (inv_pos.mpr hθ) u, div_inv_eq_mul, mul_comm]

end ScaleLaw

/-! ### Population-centered cumulative absolute deviation & hockey-stick expectation -/

section CumAbsDevCenter

/-- Population-centered cumulative absolute deviation $\sum_{i < j} |x_i - m|$ of a trajectory
`x : Fin n → ℝ` around a fixed reference center `m : ℝ` up to prefix length `j : ℕ`. -/
def cumAbsDevCenter {n : ℕ} (m : ℝ) (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), |x i - m|

/-- Unfolding lemma for `Papers.arxiv_1605_08667.cumAbsDevCenter`. -/
lemma cumAbsDevCenter_def {n : ℕ} (m : ℝ) (x : Fin n → ℝ) (j : ℕ) :
    cumAbsDevCenter m x j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), |x i - m| :=
  rfl

@[simp, grind =]
lemma cumAbsDevCenter_zero {n : ℕ} (m : ℝ) (x : Fin n → ℝ) :
    cumAbsDevCenter m x 0 = 0 := by
  simp [cumAbsDevCenter_def]

/-- One-step prefix recurrence for `cumAbsDevCenter` when `j < n`. -/
theorem cumAbsDevCenter_succ_of_lt {n : ℕ} (m : ℝ) (x : Fin n → ℝ) {j : ℕ} (hj : j < n) :
    cumAbsDevCenter m x (j + 1) = cumAbsDevCenter m x j + |x ⟨j, hj⟩ - m| := by
  rw [cumAbsDevCenter_def, cumAbsDevCenter_def]
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ i.val < j + 1) =
        insert (⟨j, hj⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.val < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < j) := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

/-- Stabilization of `cumAbsDevCenter` once `n ≤ j`: the sum ranges over all `i : Fin n`. -/
theorem cumAbsDevCenter_of_le {n : ℕ} (m : ℝ) (x : Fin n → ℝ) {j : ℕ} (hj : n ≤ j) :
    cumAbsDevCenter m x j = ∑ i : Fin n, |x i - m| := by
  rw [cumAbsDevCenter_def]
  congr 1
  ext i
  simp [lt_of_lt_of_le i.isLt hj]

/-- Nonnegativity of `cumAbsDevCenter`. -/
theorem cumAbsDevCenter_nonneg {n : ℕ} (m : ℝ) (x : Fin n → ℝ) (j : ℕ) :
    0 ≤ cumAbsDevCenter m x j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Prefix-index monotonicity of `cumAbsDevCenter m x`. -/
theorem cumAbsDevCenter_mono {n : ℕ} (m : ℝ) (x : Fin n → ℝ) :
    Monotone (cumAbsDevCenter m x) := by
  intro j₁ j₂ hj
  rw [cumAbsDevCenter_def, cumAbsDevCenter_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ abs_nonneg _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi hj

/-- `cumAbsDevCenter m · j` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_cumAbsDevCenter {n : ℕ} (m : ℝ) (j : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ cumAbsDevCenter m x j) := by
  rw [funext fun x ↦ cumAbsDevCenter_def m x j]
  fun_prop

private lemma integrable_abs_sub_of_integrable_id {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (m : ℝ) :
    Integrable (fun u : ℝ ↦ |u - m|) μ :=
  (hμ.sub (integrable_const m)).norm

private lemma card_filter_lt_eq {n j : ℕ} (hjn : j ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < j).card = j := by
  suffices (Finset.univ.filter fun i : Fin n ↦ i.val < j).card =
      (Finset.univ : Finset (Fin j)).card by simpa using this
  symm
  refine Finset.card_bij (fun (k : Fin j) _ ↦ (⟨k.val, lt_of_lt_of_le k.isLt hjn⟩ : Fin n))
    (fun k _ ↦ by simp [k.isLt])
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)) ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩

private lemma card_filter_Ico_eq {n l j : ℕ} (hlj : l ≤ j) (hjn : j ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j).card = j - l := by
  suffices (Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j).card =
      (Finset.univ : Finset (Fin (j - l))).card by simpa using this
  symm
  refine Finset.card_bij (fun (k : Fin (j - l)) _ ↦ (⟨l + k.val, by omega⟩ : Fin n))
    (fun k _ ↦ by simp; omega)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)) ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨⟨i.val - l, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- Under `IsTwoRegimeSample X l μT μY P` with integrable first moments under `μT` and `μY`,
`cumAbsDevCenter m (X · ω) j` is `P`-integrable for every `m : ℝ` and `j : ℕ`. -/
theorem IsTwoRegimeSample.integrable_cumAbsDevCenter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (m : ℝ) (j : ℕ) :
    Integrable (fun ω ↦ cumAbsDevCenter m (X · ω) j) P := by
  rw [funext fun ω ↦ cumAbsDevCenter_def m (X · ω) j]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  rcases lt_or_ge i.val l with hi | hi
  · exact (h.hasLaw_of_lt i hi).integrable_fun_comp (integrable_abs_sub_of_integrable_id hT m)
  · exact (h.hasLaw_of_le i hi).integrable_fun_comp (integrable_abs_sub_of_integrable_id hY m)

/-- Pre-break expectation of `cumAbsDevCenter`: for `j ≤ l`,
`𝔼[cumAbsDevCenter m (X · ω) j] = j * ∫ u, |u - m| ∂μT`. -/
theorem IsTwoRegimeSample.integral_cumAbsDevCenter_of_le_break {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (m : ℝ) {j : ℕ} (hjl : j ≤ l) :
    ∫ ω, cumAbsDevCenter m (X · ω) j ∂P = (j : ℝ) * ∫ u, |u - m| ∂μT := by
  have hjn : j ≤ n := hjl.trans h.le_length
  have hintT := integrable_abs_sub_of_integrable_id hT m
  let S := Finset.univ.filter fun i : Fin n ↦ i.val < j
  have hint_term : ∀ i ∈ S, Integrable (fun ω ↦ |X i ω - m|) P := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (h.hasLaw_of_lt i (lt_of_lt_of_le hi hjl)).integrable_fun_comp hintT
  rw [funext fun ω ↦ cumAbsDevCenter_def m (X · ω) j, integral_finsetSum S hint_term]
  have heq : ∀ i ∈ S, (∫ ω, |X i ω - m| ∂P) = ∫ u, |u - m| ∂μT := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (h.hasLaw_of_lt i (lt_of_lt_of_le hi hjl)).integral_comp (f := fun u : ℝ ↦ |u - m|)
      (by fun_prop)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, card_filter_lt_eq hjn, nsmul_eq_mul]

/-- Post-break expectation of `cumAbsDevCenter`: for `l ≤ j ≤ n`,
`𝔼[cumAbsDevCenter m (X · ω) j] = l * ∫ u, |u - m| ∂μT + (j - l) * ∫ u, |u - m| ∂μY`. -/
theorem IsTwoRegimeSample.integral_cumAbsDevCenter_of_break_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (m : ℝ) {j : ℕ} (hlj : l ≤ j) (hjn : j ≤ n) :
    ∫ ω, cumAbsDevCenter m (X · ω) j ∂P =
      (l : ℝ) * (∫ u, |u - m| ∂μT) + ((j : ℝ) - (l : ℝ)) * (∫ u, |u - m| ∂μY) := by
  have hintT := integrable_abs_sub_of_integrable_id hT m
  have hintY := integrable_abs_sub_of_integrable_id hY m
  let S₁ := Finset.univ.filter fun i : Fin n ↦ i.val < l
  let S₂ := Finset.univ.filter fun i : Fin n ↦ l ≤ i.val ∧ i.val < j
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    omega
  have hunion : (Finset.univ.filter fun i : Fin n ↦ i.val < j) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hint_all : ∀ i ∈ S₁ ∪ S₂, Integrable (fun ω ↦ |X i ω - m|) P := fun i _ ↦ by
    rcases lt_or_ge i.val l with hi | hi
    · exact (h.hasLaw_of_lt i hi).integrable_fun_comp hintT
    · exact (h.hasLaw_of_le i hi).integrable_fun_comp hintY
  rw [funext fun ω ↦ cumAbsDevCenter_def m (X · ω) j, integral_finsetSum _
    (fun i hi ↦ hint_all i (hunion ▸ hi)), hunion, Finset.sum_union hdisj]
  have heq₁ : ∀ i ∈ S₁, (∫ ω, |X i ω - m| ∂P) = ∫ u, |u - m| ∂μT := fun i hi ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (h.hasLaw_of_lt i hi).integral_comp (f := fun u : ℝ ↦ |u - m|) (by fun_prop)
  have heq₂ : ∀ i ∈ S₂, (∫ ω, |X i ω - m| ∂P) = ∫ u, |u - m| ∂μY := fun i hi ↦ by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (h.hasLaw_of_le i hi.1).integral_comp (f := fun u : ℝ ↦ |u - m|) (by fun_prop)
  rw [Finset.sum_congr rfl heq₁, Finset.sum_congr rfl heq₂, Finset.sum_const, Finset.sum_const,
    card_filter_lt_eq h.le_length, card_filter_Ico_eq hlj hjn, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hlj]

/-- Unified hockey-stick regression spline expectation identity for `cumAbsDevCenter`: for all
`j ≤ n`, `𝔼[cumAbsDevCenter m (X · ω) j]` decomposes into the knot-`l` linear spline basis
`1`, `max(0, j - l)`, and `max(0, l - j)` with slopes determined by the pre-break and post-break
centered first absolute moments. -/
theorem IsTwoRegimeSample.integral_cumAbsDevCenter_eq_hockeyStick {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY]
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (m : ℝ) {j : ℕ} (hjn : j ≤ n) :
    ∫ ω, cumAbsDevCenter m (X · ω) j ∂P =
      (l : ℝ) * (∫ u, |u - m| ∂μT) +
        (∫ u, |u - m| ∂μY) * max 0 ((j : ℝ) - (l : ℝ)) -
        (∫ u, |u - m| ∂μT) * max 0 ((l : ℝ) - (j : ℝ)) := by
  rcases le_total j l with hjl | hlj
  · have hjlR : (j : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hjl
    rw [h.integral_cumAbsDevCenter_of_le_break hT m hjl,
      max_eq_left (sub_nonpos.mpr hjlR), max_eq_right (sub_nonneg.mpr hjlR)]
    ring
  · have hljR : (l : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlj
    rw [h.integral_cumAbsDevCenter_of_break_le hT hY m hlj hjn,
      max_eq_right (sub_nonneg.mpr hljR), max_eq_left (sub_nonpos.mpr hljR)]
    ring

/-- Under a homogeneous sample `IsHomogeneousSample X μ P` with finite first moment, the
expectation of `cumAbsDevCenter m (X · ω) j` is purely linear in `j ≤ n` with zero knot jump. -/
theorem IsHomogeneousSample.integral_cumAbsDevCenter {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsHomogeneousSample X μ P) (hμ : Integrable (id : ℝ → ℝ) μ) (m : ℝ) {j : ℕ}
    (hjn : j ≤ n) :
    ∫ ω, cumAbsDevCenter m (X · ω) j ∂P = (j : ℝ) * ∫ u, |u - m| ∂μ :=
  (h.isTwoRegimeSample le_rfl).integral_cumAbsDevCenter_of_le_break hμ m hjn

end CumAbsDevCenter

/-! ### Cumulative absolute deviation about the sample median -/

section CumAbsDevMedian

/-- Cumulative absolute deviation statistic $V_j = \sum_{i < j} |x_i - \tilde{x}|$ of a nonempty
sample `x : Fin n → ℝ` (`[NeZero n]`) around its central order-statistic sample median
`ProbabilityTheory.centralSampleMedian x`. -/
def cumAbsDevMedian {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), |x i - centralSampleMedian x|

/-- Unfolding lemma for `Papers.arxiv_1605_08667.cumAbsDevMedian`. -/
lemma cumAbsDevMedian_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : ℕ) :
    cumAbsDevMedian x j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j), |x i - centralSampleMedian x| :=
  rfl

/-- `cumAbsDevMedian x j` coincides with `cumAbsDevCenter` centered at `centralSampleMedian x`. -/
theorem cumAbsDevMedian_eq_cumAbsDevCenter {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : ℕ) :
    cumAbsDevMedian x j = cumAbsDevCenter (centralSampleMedian x) x j :=
  rfl

@[simp, grind =]
lemma cumAbsDevMedian_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    cumAbsDevMedian x 0 = 0 :=
  cumAbsDevCenter_zero (centralSampleMedian x) x

/-- One-step prefix recurrence for `cumAbsDevMedian` when `j < n`. -/
theorem cumAbsDevMedian_succ_of_lt {n : ℕ} [NeZero n] (x : Fin n → ℝ) {j : ℕ} (hj : j < n) :
    cumAbsDevMedian x (j + 1) =
      cumAbsDevMedian x j + |x ⟨j, hj⟩ - centralSampleMedian x| :=
  cumAbsDevCenter_succ_of_lt (centralSampleMedian x) x hj

/-- Stabilization of `cumAbsDevMedian` once `n ≤ j`: the sum ranges over all `i : Fin n`. -/
theorem cumAbsDevMedian_of_le {n : ℕ} [NeZero n] (x : Fin n → ℝ) {j : ℕ} (hj : n ≤ j) :
    cumAbsDevMedian x j = ∑ i : Fin n, |x i - centralSampleMedian x| :=
  cumAbsDevCenter_of_le (centralSampleMedian x) x hj

/-- Nonnegativity of `cumAbsDevMedian`. -/
theorem cumAbsDevMedian_nonneg {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : ℕ) :
    0 ≤ cumAbsDevMedian x j :=
  cumAbsDevCenter_nonneg (centralSampleMedian x) x j

/-- Prefix-index monotonicity of `cumAbsDevMedian x`. -/
theorem cumAbsDevMedian_mono {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    Monotone (cumAbsDevMedian x) :=
  cumAbsDevCenter_mono (centralSampleMedian x) x

/-- A constant trajectory has zero cumulative absolute deviation about its median. -/
@[simp]
theorem cumAbsDevMedian_const {n : ℕ} [NeZero n] (c : ℝ) (j : ℕ) :
    cumAbsDevMedian (fun _ : Fin n ↦ c) j = 0 := by
  simp [cumAbsDevMedian_def, centralSampleMedian_const]

/-- Exact translation invariance of `cumAbsDevMedian`: shifting every coordinate by a constant
`c : ℝ` leaves `cumAbsDevMedian` unchanged. -/
@[simp]
theorem cumAbsDevMedian_add_const {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c : ℝ) (j : ℕ) :
    cumAbsDevMedian (fun i ↦ x i + c) j = cumAbsDevMedian x j := by
  simp only [cumAbsDevMedian_def, centralSampleMedian_add_const, add_sub_add_right_eq_sub]

/-- Full scalar homogeneity of `ProbabilityTheory.centralSampleMedian` for arbitrary real
multipliers `s : ℝ` (positive, zero, or negative). -/
theorem centralSampleMedian_const_mul {n : ℕ} [NeZero n] (s : ℝ) (x : Fin n → ℝ) :
    centralSampleMedian (fun i ↦ s * x i) = s * centralSampleMedian x := by
  rcases le_or_gt 0 s with hs | hs
  · exact centralSampleMedian_smul hs x
  · have hneg : (fun i : Fin n ↦ s * x i) = -(fun i : Fin n ↦ (-s) * x i) := by ext i; simp
    rw [hneg, centralSampleMedian_neg, centralSampleMedian_smul (neg_nonneg.mpr hs.le)]
    ring

/-- Exact scale equivariance of `cumAbsDevMedian` for all `s : ℝ`: multiplying every coordinate by
`s` scales `cumAbsDevMedian` by `|s|`. -/
theorem cumAbsDevMedian_const_mul {n : ℕ} [NeZero n] (s : ℝ) (x : Fin n → ℝ) (j : ℕ) :
    cumAbsDevMedian (fun i ↦ s * x i) j = |s| * cumAbsDevMedian x j := by
  rw [cumAbsDevMedian_def, cumAbsDevMedian_def, centralSampleMedian_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, abs_mul]

/-- `cumAbsDevMedian · j` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_cumAbsDevMedian {n : ℕ} [NeZero n] (j : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ cumAbsDevMedian x j) := by
  rw [funext fun x ↦ cumAbsDevMedian_def x j]
  fun_prop

/-- The absolute value of `centralSampleMedian x` is bounded by the $\ell^1$ sum of sample
magnitudes `∑ k : Fin n, |x k|`. -/
theorem abs_centralSampleMedian_le_sum_abs {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    |centralSampleMedian x| ≤ ∑ k : Fin n, |x k| := by
  refine abs_le.mpr ⟨le_centralSampleMedian_of_forall_le fun i ↦ neg_le_of_abs_le
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i)),
    centralSampleMedian_le_of_forall_le fun i ↦ (le_abs_self (x i)).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i))⟩

/-- Pointwise linear domination of each absolute deviation around the sample median:
`|x i - centralSampleMedian x| ≤ |x i| + ∑ k : Fin n, |x k|`. -/
theorem abs_sub_centralSampleMedian_le {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    |x i - centralSampleMedian x| ≤ |x i| + ∑ k : Fin n, |x k| :=
  (abs_sub (x i) _).trans (add_le_add le_rfl (abs_centralSampleMedian_le_sum_abs x))

/-- Under `IsTwoRegimeSample X l μT μY P`, finite first absolute moments of `μT` and `μY` ensure
that the median-deviation process `cumAbsDevMedian (X · ω) j` is `P`-integrable for all `j : ℕ`,
without requiring finite second moments. -/
theorem IsTwoRegimeSample.integrable_cumAbsDevMedian {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {l : ℕ} {μT μY : Measure ℝ} {P : Measure Ω}
    (h : IsTwoRegimeSample X l μT μY P) (hT : Integrable (id : ℝ → ℝ) μT)
    (hY : Integrable (id : ℝ → ℝ) μY) (j : ℕ) :
    Integrable (fun ω ↦ cumAbsDevMedian (X · ω) j) P := by
  have hint_abs : ∀ k : Fin n, Integrable (fun ω ↦ |X k ω|) P := fun k ↦ by
    rcases lt_or_ge k.val l with hk | hk
    · exact ((h.hasLaw_of_lt k hk).integrable hT).norm
    · exact ((h.hasLaw_of_le k hk).integrable hY).norm
  have hint_sum : Integrable (fun ω ↦ ∑ k : Fin n, |X k ω|) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hint_abs k
  have hdom : Integrable
      (fun ω ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < j),
        (|X i ω| + ∑ k : Fin n, |X k ω|)) P :=
    integrable_finsetSum _ fun i _ ↦ (hint_abs i).add hint_sum
  have hae_vec : AEMeasurable (fun ω (k : Fin n) ↦ X k ω) P := AEMeasurable.of_eval h.aemeasurable
  have haesm : AEStronglyMeasurable (fun ω ↦ cumAbsDevMedian (X · ω) j) P :=
    ((measurable_cumAbsDevMedian j).comp_aemeasurable hae_vec).aestronglyMeasurable
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cumAbsDevMedian_nonneg (X · ω) j), cumAbsDevMedian_def]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_centralSampleMedian_le (X · ω) i

end CumAbsDevMedian

/-! ### Gaussian and Lévy $\alpha$-stable regime regularity bridges -/

section StableAndGaussianBridges

/-- Every scalar Lévy $\alpha$-stable law `TauCeti.Probability.stableMeasure α β s m` with valid
shape `α ∈ Set.Ioc 0 2`, valid skewness `|β| ≤ 1`, and positive scale `0 < s` is atomless
(`NullSingletonClass`). -/
theorem noAtoms_stableMeasure_of_pos {α β : ℝ} {s : ℝ≥0} {m : ℝ}
    (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1) (hs : 0 < s) :
    NullSingletonClass (TauCeti.Probability.stableMeasure α β s m) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α β s m) :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ s m
  have hexp : Integrable fun t : ℝ ↦ Real.exp (-|(s : ℝ) * t| ^ α) := by
    have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα.1 (q := 0)).2
      (by norm_num)
    simp only [Real.rpow_zero, one_mul] at h0
    exact h0.comp_mul_left' (NNReal.coe_pos.2 hs).ne'
  have hchar : Integrable (charFun (TauCeti.Probability.stableMeasure α β s m)) :=
    hexp.mono' continuous_charFun.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦
      (TauCeti.Probability.norm_charFun_stableMeasure hα hβ s m t).le)
  rw [Measure.eq_withDensity_charFunDensity hchar]
  infer_instance

/-- Every scalar Lévy $\alpha$-stable law `TauCeti.Probability.stableMeasure α β s m` with
`α ∈ Set.Ioc 1 2` and `|β| ≤ 1` has a finite first absolute moment (`Integrable id`). -/
theorem integrable_id_stableMeasure_of_one_lt {α β : ℝ} {s : ℝ≥0} {m : ℝ}
    (hα : α ∈ Set.Ioc 1 2) (hβ : |β| ≤ 1) :
    Integrable (id : ℝ → ℝ) (TauCeti.Probability.stableMeasure α β s m) := by
  have hα0 : α ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have hrpow : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ))
      (TauCeti.Probability.stableMeasure α β s m) :=
    (TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα0 hβ zero_lt_one).mpr
      (Or.inr (Or.inr hα.1))
  exact (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa using hrpow)

/-- Every non-degenerate real Gaussian law `gaussianReal m v` with positive variance `0 < v` is
atomless (`NullSingletonClass`). -/
theorem noAtoms_gaussianReal_of_pos {m : ℝ} {v : ℝ≥0} (hv : 0 < v) :
    NullSingletonClass (gaussianReal m v) :=
  nullSingletonClass_gaussianReal hv.ne'

/-- Every real Gaussian law `gaussianReal m v` has a finite first absolute moment
(`Integrable id`). -/
theorem integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (id : ℝ → ℝ) (gaussianReal m v) :=
  memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)

/-- Intended-domain heavy-tailed non-vacuity benchmark: on the length-`1800` symmetric
Lévy-stable scale-break trajectory (`l = 800`, pre-break law `stableMeasure 1.9 0 2 0`, post-break
law `stableMeasure 1.9 0 4 0`), `twoRegimeProductLaw 1800 800` is a probability measure whose
coordinate process satisfies `IsTwoRegimeSample` with distinct atomless marginals and `L¹`-finite
`cumAbsDevMedian` at every prefix `j`, whereas both regime marginals and every sample coordinate
have infinite second moments. -/
theorem levyStable_break_benchmark_1800_800 :
    let μT := TauCeti.Probability.stableMeasure 1.9 0 2 0
    let μY := TauCeti.Probability.stableMeasure 1.9 0 4 0
    let P := twoRegimeProductLaw 1800 800 μT μY
    IsProbabilityMeasure P ∧
      NullSingletonClass μT ∧
      NullSingletonClass μY ∧
      μT ≠ μY ∧
      IsTwoRegimeSample (fun i (x : Fin 1800 → ℝ) ↦ x i) 800 μT μY P ∧
      (∀ j : ℕ, Integrable (fun x : Fin 1800 → ℝ ↦ cumAbsDevMedian x j) P) ∧
      ¬ Integrable (fun u : ℝ ↦ u ^ 2) μT ∧
      ¬ Integrable (fun u : ℝ ↦ u ^ 2) μY ∧
      ∀ i : Fin 1800, ¬ Integrable (fun x : Fin 1800 → ℝ ↦ (x i) ^ 2) P := by
  intro μT μY P
  have hα1 : (1.9 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hα0 : (1.9 : ℝ) ∈ Set.Ioc 0 2 := by norm_num
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  let _ : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 hβ 2 0
  let _ : IsProbabilityMeasure μY :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα0 hβ 4 0
  have hSample : IsTwoRegimeSample (fun i (x : Fin 1800 → ℝ) ↦ x i) 800 μT μY P :=
    isTwoRegimeSample_twoRegimeProductLaw (by omega) μT μY
  have hne : μT ≠ μY := by
    intro heq
    have hnorm := congrArg (fun ν : Measure ℝ ↦ ‖charFun ν 1‖) heq
    dsimp only [μT, μY] at hnorm
    rw [TauCeti.Probability.norm_charFun_stableMeasure hα0 hβ 2 0 1,
      TauCeti.Probability.norm_charFun_stableMeasure hα0 hβ 4 0 1] at hnorm
    have hlt : (2 : ℝ) ^ (1.9 : ℝ) < (4 : ℝ) ^ (1.9 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hexp : Real.exp (-|(2 : ℝ) * 1| ^ (1.9 : ℝ)) ≠
        Real.exp (-|(4 : ℝ) * 1| ^ (1.9 : ℝ)) := by
      rw [ne_eq, Real.exp_eq_exp, abs_of_pos (by norm_num), abs_of_pos (by norm_num),
        mul_one, mul_one, neg_inj]
      exact hlt.ne
    exact hexp hnorm
  have hnotSqT : ¬ Integrable (fun u : ℝ ↦ u ^ 2) μT := by
    rw [TauCeti.Probability.integrable_sq_stableMeasure_iff hα0 hβ]
    norm_num
  have hnotSqY : ¬ Integrable (fun u : ℝ ↦ u ^ 2) μY := by
    rw [TauCeti.Probability.integrable_sq_stableMeasure_iff hα0 hβ]
    norm_num
  refine ⟨inferInstance, noAtoms_stableMeasure_of_pos hα0 hβ (by norm_num),
    noAtoms_stableMeasure_of_pos hα0 hβ (by norm_num), hne, hSample,
    hSample.integrable_cumAbsDevMedian (integrable_id_stableMeasure_of_one_lt hα1 hβ)
      (integrable_id_stableMeasure_of_one_lt hα1 hβ),
    hnotSqT, hnotSqY, fun i ↦ ?_⟩
  rcases lt_or_ge i.val 800 with hi | hi
  · rw [(hSample.hasLaw_of_lt i hi).integrable_sq_stableMeasure_iff hα0 hβ]
    norm_num
  · rw [(hSample.hasLaw_of_le i hi).integrable_sq_stableMeasure_iff hα0 hβ]
    norm_num

end StableAndGaussianBridges

end Papers.arxiv_1605_08667
