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

public import PaperLib.Statistics.Nonparametric.AnsariBradley.Asymptotic
public import Papers.arxiv_1605_08667.MarsSpline
public import Papers.arxiv_1605_08667.QuantileVariance

/-!
# End-to-End Scale-Break Hypothesis Test, Scale-Family Invariance, and Section 3 Benchmarks

This module synthesizes the two-regime scale-break time-series model (`RegimeModel`), the
piecewise-linear MARS median-deviation spline (`MarsSpline`), the cumulative second-moment baseline
(`QuantileVariance`), and the Ansari–Bradley two-sample dispersion test
(`PaperLib.Statistics.Nonparametric.AnsariBradley.{Basic,Asymptotic}`) for `arXiv:1605.08667v1`
(*Structural break detection method based on the Adaptive Regression Splines technique*, by Daniel
Kucharczyk, Agnieszka Wyłomańska, and Radosław Zimroz).

## Main declarations

- **Two-regime Ansari–Bradley statistics and $p$-values**: `castBreakTuple`,
  `twoRegimeAnsariBradleyStat`, `twoRegimeAnsariBradleyZStat`,
  `twoRegimeAnsariBradleyLeftPValue`, `twoRegimeAnsariBradleyRightPValue`,
  `twoRegimeAnsariBradleyTwoSidedPValue`, `twoRegimeAnsariBradleyStat_eq_append`,
  `twoRegimeAnsariBradleyZStat_eq_append`, `twoRegimeAnsariBradleyZStat_const_mul_of_injective`.
- **Exact null moments, scale-parameter invariance, and asymptotic calibration**:
  `IsHomogeneousSample.hasLaw_tupleRank`,
  `IsHomogeneousSample.integral_twoRegimeAnsariBradleyZStat`,
  `IsHomogeneousSample.variance_twoRegimeAnsariBradleyZStat`,
  `IsTwoRegimeSample.integral_twoRegimeAnsariBradleyZStat_of_forall_cdf_eq`,
  `IsTwoRegimeSample.variance_twoRegimeAnsariBradleyZStat_of_forall_cdf_eq`,
  `twoRegimeProductLaw_scaleLaw_eq_map`,
  `hasLaw_twoRegimeAnsariBradleyZStat_scaleLaw_eq`,
  `tendstoInDistribution_twoRegimeAnsariBradleyZStat`,
  `tendsto_sSup_abs_measureReal_twoRegimeAnsariBradleyZStat_le_sub_cdf`,
  `tendsto_measureReal_twoRegimeAnsariBradleyTwoSidedPValue_le`,
  `tendsto_measureReal_twoRegimeAnsariBradleyLeftPValue_le`.
- **End-to-end scale-break synthesis and Section 3 simulation benchmarks**:
  `scaleBreak_end_to_end_synthesis`,
  `gaussian_scaleBreak_benchmark_1800_800`,
  `permuted_stable_null_benchmark_1800`.

## Source correspondence

From `kucharczyk_wylomanska_zimroz.tex` (`arXiv:1605.08667v1`):

- `\label{sec:scaleBased}`, `\label{eq:ansariStats}`, `\label{eq:ranksEven}`,
  `\label{eq:ranksOdd}`, `\label{eq:ansariStatsW}` (lines 262–283): pooled pre/post-break
  Ansari–Bradley test statistics, null moments, limiting $\mathcal{N}(0, 1)$ distribution, and
  asymptotic Type I error calibration (`twoRegimeAnsariBradleyStat`,
  `twoRegimeAnsariBradleyZStat`, `tendstoInDistribution_twoRegimeAnsariBradleyZStat`,
  `tendsto_measureReal_twoRegimeAnsariBradleyTwoSidedPValue_le`).
- `\label{sec:methodology}` (lines 360–366): scale-parameter CDF invariance
  $F(x; s, \theta) = F(x / s; 1, \theta)$ (`twoRegimeProductLaw_scaleLaw_eq_map`,
  `hasLaw_twoRegimeAnsariBradleyZStat_scaleLaw_eq`) and unified $V_j$ vs $C_j$ synthesis
  (`scaleBreak_end_to_end_synthesis`).
- `\label{sec:simulations}` (lines 373–448): Gaussian and Lévy $\alpha$-stable benchmark
  configurations (`gaussian_scaleBreak_benchmark_1800_800`, `permuted_stable_null_benchmark_1800`).

## Formalization notes

None (discrepancies in printed Eq. (8) centering, single-sample $m \to \infty$ limit, and
lower-tail $p$-value $\Phi(W^*)$ are documented in `README.md` under `## Formalization Notes` and
in `Papers/arxiv_1605_08667/Errata.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1605_08667

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Two-regime Ansari–Bradley dispersion statistics and $p$-values -/

section TwoRegimeAnsariBradley

/-- Cast a length-`n` real sample to `Fin (l + (n - l)) → ℝ` when `l ≤ n`. -/
def castBreakTuple {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    Fin (l + (n - l)) → ℝ :=
  fun i ↦ x (Fin.cast (Nat.add_sub_of_le hl) i)

/-- Unfolding lemma for `castBreakTuple`. -/
lemma castBreakTuple_def {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) (i : Fin (l + (n - l))) :
    castBreakTuple hl x i = x (Fin.cast (Nat.add_sub_of_le hl) i) := rfl

@[simp]
lemma castBreakTuple_apply {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) (i : Fin (l + (n - l))) :
    castBreakTuple hl x i = x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_sub_of_le hl).le⟩ := rfl

lemma measurable_castBreakTuple {l n : ℕ} (hl : l ≤ n) :
    Measurable (castBreakTuple hl) := by
  unfold castBreakTuple
  fun_prop

lemma injective_castBreakTuple_iff {l n : ℕ} (hl : l ≤ n) {x : Fin n → ℝ} :
    Function.Injective (castBreakTuple hl x) ↔ Function.Injective x := by
  constructor
  · intro h i j hij
    have h1 := h (a₁ := Fin.cast (Nat.add_sub_of_le hl).symm i)
      (a₂ := Fin.cast (Nat.add_sub_of_le hl).symm j) (by simp [hij])
    simpa using h1
  · intro h i j hij
    exact Fin.cast_injective _ (h hij)

/-- The Ansari–Bradley two-sample dispersion statistic $W$ pooling the pre-break segment of length
`l` and post-break segment of length `n - l` of a sample `x : Fin n → ℝ`. -/
def twoRegimeAnsariBradleyStat (l n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hl : l ≤ n then ansariBradleyStat l (n - l) (castBreakTuple hl x) else 0

/-- Unfolding lemma for `twoRegimeAnsariBradleyStat`. -/
lemma twoRegimeAnsariBradleyStat_def (l n : ℕ) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyStat l n x =
      if hl : l ≤ n then ansariBradleyStat l (n - l) (castBreakTuple hl x) else 0 := rfl

lemma twoRegimeAnsariBradleyStat_of_le {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyStat l n x = ansariBradleyStat l (n - l) (castBreakTuple hl x) :=
  dite_eq_left hl

/-- Standardized Ansari–Bradley statistic $W^*$ pooling the pre-break segment of length `l` and
post-break segment of length `n - l` of `x : Fin n → ℝ`. -/
def twoRegimeAnsariBradleyZStat (l n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hl : l ≤ n then ansariBradleyZStat l (n - l) (castBreakTuple hl x) else 0

/-- Unfolding lemma for `twoRegimeAnsariBradleyZStat`. -/
lemma twoRegimeAnsariBradleyZStat_def (l n : ℕ) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyZStat l n x =
      if hl : l ≤ n then ansariBradleyZStat l (n - l) (castBreakTuple hl x) else 0 := rfl

lemma twoRegimeAnsariBradleyZStat_of_le {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyZStat l n x = ansariBradleyZStat l (n - l) (castBreakTuple hl x) :=
  dite_eq_left hl

/-- Lower-tail Ansari–Bradley normal $p$-value $\Phi(W^*)$ for break index `l ≤ n`. -/
def twoRegimeAnsariBradleyLeftPValue (l n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hl : l ≤ n then ansariBradleyLeftPValue l (n - l) (castBreakTuple hl x) else 1

/-- Unfolding lemma for `twoRegimeAnsariBradleyLeftPValue`. -/
lemma twoRegimeAnsariBradleyLeftPValue_def (l n : ℕ) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyLeftPValue l n x =
      if hl : l ≤ n then ansariBradleyLeftPValue l (n - l) (castBreakTuple hl x) else 1 := rfl

lemma twoRegimeAnsariBradleyLeftPValue_of_le {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyLeftPValue l n x =
      ansariBradleyLeftPValue l (n - l) (castBreakTuple hl x) :=
  dite_eq_left hl

/-- Upper-tail Ansari–Bradley normal $p$-value $1 - \Phi(W^*)$ for break index `l ≤ n`. -/
def twoRegimeAnsariBradleyRightPValue (l n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hl : l ≤ n then ansariBradleyRightPValue l (n - l) (castBreakTuple hl x) else 1

/-- Unfolding lemma for `twoRegimeAnsariBradleyRightPValue`. -/
lemma twoRegimeAnsariBradleyRightPValue_def (l n : ℕ) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyRightPValue l n x =
      if hl : l ≤ n then ansariBradleyRightPValue l (n - l) (castBreakTuple hl x) else 1 := rfl

lemma twoRegimeAnsariBradleyRightPValue_of_le {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyRightPValue l n x =
      ansariBradleyRightPValue l (n - l) (castBreakTuple hl x) :=
  dite_eq_left hl

/-- Two-sided Ansari–Bradley normal $p$-value $2(1 - \Phi(|W^*|))$ for break index `l ≤ n`. -/
def twoRegimeAnsariBradleyTwoSidedPValue (l n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hl : l ≤ n then ansariBradleyTwoSidedPValue l (n - l) (castBreakTuple hl x) else 1

/-- Unfolding lemma for `twoRegimeAnsariBradleyTwoSidedPValue`. -/
lemma twoRegimeAnsariBradleyTwoSidedPValue_def (l n : ℕ) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyTwoSidedPValue l n x =
      if hl : l ≤ n then ansariBradleyTwoSidedPValue l (n - l) (castBreakTuple hl x) else 1 := rfl

lemma twoRegimeAnsariBradleyTwoSidedPValue_of_le {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyTwoSidedPValue l n x =
      ansariBradleyTwoSidedPValue l (n - l) (castBreakTuple hl x) :=
  dite_eq_left hl

/-- Expressing `twoRegimeAnsariBradleyStat` on the concatenated pre-break and post-break segments
`Fin.append (preBreakSample l hl x) (postBreakSample l hl x)`. -/
theorem twoRegimeAnsariBradleyStat_eq_append {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyStat l n x =
      ansariBradleyStat l (n - l)
        (Fin.append (preBreakSample l hl x) (postBreakSample l hl x)) := by
  rw [twoRegimeAnsariBradleyStat_of_le hl]
  congr 1
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [castBreakTuple_apply]
  · simp [castBreakTuple_apply]

/-- Expressing `twoRegimeAnsariBradleyZStat` on the concatenated pre-break and post-break segments
`Fin.append (preBreakSample l hl x) (postBreakSample l hl x)`. -/
theorem twoRegimeAnsariBradleyZStat_eq_append {l n : ℕ} (hl : l ≤ n) (x : Fin n → ℝ) :
    twoRegimeAnsariBradleyZStat l n x =
      ansariBradleyZStat l (n - l)
        (Fin.append (preBreakSample l hl x) (postBreakSample l hl x)) := by
  rw [twoRegimeAnsariBradleyZStat_of_le hl]
  congr 1
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [castBreakTuple_apply]
  · simp [castBreakTuple_apply]

theorem measurable_twoRegimeAnsariBradleyStat (l n : ℕ) :
    Measurable (twoRegimeAnsariBradleyStat l n) := by
  by_cases hl : l ≤ n
  · have heq : twoRegimeAnsariBradleyStat l n =
        fun x ↦ ansariBradleyStat l (n - l) (castBreakTuple hl x) := by
      ext x; exact twoRegimeAnsariBradleyStat_of_le hl x
    rw [heq]
    exact (measurable_ansariBradleyStat l (n - l)).comp (measurable_castBreakTuple hl)
  · have heq : twoRegimeAnsariBradleyStat l n = fun _ ↦ 0 := by
      ext x; simp [twoRegimeAnsariBradleyStat_def, hl]
    rw [heq]
    exact measurable_const

theorem measurable_twoRegimeAnsariBradleyZStat (l n : ℕ) :
    Measurable (twoRegimeAnsariBradleyZStat l n) := by
  by_cases hl : l ≤ n
  · have heq : twoRegimeAnsariBradleyZStat l n =
        fun x ↦ ansariBradleyZStat l (n - l) (castBreakTuple hl x) := by
      ext x; exact twoRegimeAnsariBradleyZStat_of_le hl x
    rw [heq]
    exact (measurable_ansariBradleyZStat l (n - l)).comp (measurable_castBreakTuple hl)
  · have heq : twoRegimeAnsariBradleyZStat l n = fun _ ↦ 0 := by
      ext x; simp [twoRegimeAnsariBradleyZStat_def, hl]
    rw [heq]
    exact measurable_const

theorem measurable_twoRegimeAnsariBradleyTwoSidedPValue (l n : ℕ) :
    Measurable (twoRegimeAnsariBradleyTwoSidedPValue l n) := by
  by_cases hl : l ≤ n
  · have heq : twoRegimeAnsariBradleyTwoSidedPValue l n =
        fun x ↦ ansariBradleyTwoSidedPValue l (n - l) (castBreakTuple hl x) := by
      ext x; exact twoRegimeAnsariBradleyTwoSidedPValue_of_le hl x
    rw [heq]
    exact (measurable_ansariBradleyTwoSidedPValue l (n - l)).comp (measurable_castBreakTuple hl)
  · have heq : twoRegimeAnsariBradleyTwoSidedPValue l n = fun _ ↦ 1 := by
      ext x; simp [twoRegimeAnsariBradleyTwoSidedPValue_def, hl]
    rw [heq]
    exact measurable_const

/-- Nonzero scalar multiplication leaves `twoRegimeAnsariBradleyZStat` unchanged on injective
samples (and for positive scalars on all samples). -/
theorem twoRegimeAnsariBradleyZStat_const_mul_of_injective {l n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {c : ℝ} (hc : c ≠ 0) :
    twoRegimeAnsariBradleyZStat l n (fun i ↦ c * x i) = twoRegimeAnsariBradleyZStat l n x := by
  by_cases hl : l ≤ n
  · rw [twoRegimeAnsariBradleyZStat_of_le hl, twoRegimeAnsariBradleyZStat_of_le hl]
    exact ansariBradleyZStat_const_mul_of_injective l (n - l) hc
      ((injective_castBreakTuple_iff hl).mpr hx)
  · simp [twoRegimeAnsariBradleyZStat_def, hl]

end TwoRegimeAnsariBradley

/-! ### Exact null moments, scale invariance, and asymptotic calibration -/

section NullTheoryAndScaleInvariance

/-- Under the homogeneous null hypothesis `IsHomogeneousSample X μ P` with atomless marginal `μ`,
the tuple rank of `X` follows the uniform permutation law on `Equiv.Perm (Fin n)`. -/
theorem IsHomogeneousSample.hasLaw_tupleRank {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ] {P : Measure Ω}
    (hX : IsHomogeneousSample X μ P) :
    HasLaw (fun ω ↦ tupleRank (fun i ↦ X i ω)) (Equiv.Perm.uniformMeasure (Fin n)) P :=
  hasLaw_tupleRank_of_iIndepFun_noAtoms hX.iIndepFun hX.hasLaw

/-- Under the homogeneous null hypothesis with atomless `μ` and `l ≤ n`,
`twoRegimeAnsariBradleyZStat` has exact expectation `0`. -/
theorem IsHomogeneousSample.integral_twoRegimeAnsariBradleyZStat {Ω : Type*} [MeasurableSpace Ω]
    {n l : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ] {P : Measure Ω}
    (hX : IsHomogeneousSample X μ P) (hl : l ≤ n) :
    (∫ ω, twoRegimeAnsariBradleyZStat l n (fun i ↦ X i ω) ∂P) = 0 := by
  by_cases hn : n = 0
  · subst hn
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    simp [twoRegimeAnsariBradleyZStat_of_le, ansariBradleyZStat_def, linearRankZStat_def]
  · have heq : (fun ω ↦ twoRegimeAnsariBradleyZStat l n (fun i ↦ X i ω)) =
        fun ω ↦ ansariBradleyZStat l (n - l) (fun i ↦ castBreakTuple hl (fun j ↦ X j ω) i) := by
      ext ω; exact twoRegimeAnsariBradleyZStat_of_le hl _
    rw [heq]
    have hind : ProbabilityTheory.iIndepFun
        (fun (i : Fin (l + (n - l))) ω ↦ X (Fin.cast (Nat.add_sub_of_le hl) i) ω) P :=
      hX.iIndepFun.precomp (Fin.cast_injective (Nat.add_sub_of_le hl))
    exact integral_ansariBradleyZStat_of_iIndepFun_noAtoms (by omega) hind fun i ↦ hX.hasLaw _

/-- Under the homogeneous null hypothesis with atomless `μ`, `1 ≤ l`, `l + 1 ≤ n`, and `3 ≤ n`,
`twoRegimeAnsariBradleyZStat` has exact unit variance `1`. -/
theorem IsHomogeneousSample.variance_twoRegimeAnsariBradleyZStat {Ω : Type*} [MeasurableSpace Ω]
    {n l : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ] {P : Measure Ω}
    (hX : IsHomogeneousSample X μ P) (hl0 : 1 ≤ l) (hln : l + 1 ≤ n) (hn3 : 3 ≤ n) :
    variance (fun ω ↦ twoRegimeAnsariBradleyZStat l n (fun i ↦ X i ω)) P = 1 := by
  have hl : l ≤ n := by omega
  have heq : (fun ω ↦ twoRegimeAnsariBradleyZStat l n (fun i ↦ X i ω)) =
      fun ω ↦ ansariBradleyZStat l (n - l) (fun i ↦ castBreakTuple hl (fun j ↦ X j ω) i) := by
    ext ω; exact twoRegimeAnsariBradleyZStat_of_le hl _
  rw [heq]
  have hind : ProbabilityTheory.iIndepFun
      (fun (i : Fin (l + (n - l))) ω ↦ X (Fin.cast (Nat.add_sub_of_le hl) i) ω) P :=
    hX.iIndepFun.precomp (Fin.cast_injective (Nat.add_sub_of_le hl))
  exact variance_ansariBradleyZStat_of_iIndepFun_noAtoms (by omega) (by omega) (by omega)
    hind fun i ↦ hX.hasLaw _

/-- Exact null expectation `0` for a two-regime sample whose pre-break and post-break cumulative
distribution functions coincide (`∀ u, cdf μT u = cdf μY u`). -/
theorem IsTwoRegimeSample.integral_twoRegimeAnsariBradleyZStat_of_forall_cdf_eq
    {Ω : Type*} [MeasurableSpace Ω] {n l : ℕ} {X : Fin n → Ω → ℝ} {μT μY : Measure ℝ}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] [NullSingletonClass μT] {P : Measure Ω}
    (hX : IsTwoRegimeSample X l μT μY P)
    (hcdf : ∀ u : ℝ, cdf μT u = cdf μY u) (hl : l ≤ n) :
    (∫ ω, twoRegimeAnsariBradleyZStat l n (fun i ↦ X i ω) ∂P) = 0 :=
  (hX.isHomogeneousSample_of_forall_cdf_eq hcdf).integral_twoRegimeAnsariBradleyZStat hl

/-- Exact null unit variance `1` for a two-regime sample whose pre-break and post-break cumulative
distribution functions coincide (`∀ u, cdf μT u = cdf μY u`). -/
theorem IsTwoRegimeSample.variance_twoRegimeAnsariBradleyZStat_of_forall_cdf_eq
    {Ω : Type*} [MeasurableSpace Ω] {n l : ℕ} {X : Fin n → Ω → ℝ} {μT μY : Measure ℝ}
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] [NullSingletonClass μT] {P : Measure Ω}
    (hX : IsTwoRegimeSample X l μT μY P)
    (hcdf : ∀ u : ℝ, cdf μT u = cdf μY u) (hl0 : 1 ≤ l) (hln : l + 1 ≤ n) (hn3 : 3 ≤ n) :
    variance (fun ω ↦ twoRegimeAnsariBradleyZStat l n (fun i ↦ X i ω)) P = 1 :=
  (hX.isHomogeneousSample_of_forall_cdf_eq hcdf).variance_twoRegimeAnsariBradleyZStat hl0 hln hn3

/-- Rescaling the pre-break and post-break distributions in `twoRegimeProductLaw` by `sT` and `sY`
is the pushforward of `twoRegimeProductLaw n l μT μY` under piecewise coordinate scaling. -/
theorem twoRegimeProductLaw_scaleLaw_eq_map (n l : ℕ) (μT μY : Measure ℝ)
    [IsProbabilityMeasure μT] [IsProbabilityMeasure μY] (sT sY : ℝ) :
    twoRegimeProductLaw n l (scaleLaw sT μT) (scaleLaw sY μY) =
      (twoRegimeProductLaw n l μT μY).map
        (fun x : Fin n → ℝ ↦ fun i ↦ (if i.val < l then sT else sY) * x i) := by
  let f : Fin n → ℝ → ℝ := fun i u ↦ (if i.val < l then sT else sY) * u
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ by unfold f; fun_prop
  have hpi_eq :
      twoRegimeRegimeLaw l (scaleLaw sT μT) (scaleLaw sY μY) =
        fun i ↦ (twoRegimeRegimeLaw l μT μY i).map (f i) := by
    ext i
    by_cases hi : i.val < l
    · simp [f, hi, scaleLaw_def]
    · rw [twoRegimeRegimeLaw_of_le (scaleLaw sT μT) (scaleLaw sY μY) (not_lt.mp hi),
        twoRegimeRegimeLaw_of_le μT μY (not_lt.mp hi)]
      simp [f, hi, scaleLaw_def]
  rw [twoRegimeProductLaw_def, twoRegimeProductLaw_def, hpi_eq,
    ← Measure.pi_map_pi fun i ↦ (hf_meas i).aemeasurable]

/-- Scale-family invariance under the null hypothesis (Section 2.3, Eq. (19)): for any atomless
base law `μ₀` and any positive scale parameter `s > 0`, the distribution of
`twoRegimeAnsariBradleyZStat l n id` under `twoRegimeProductLaw n l (scaleLaw s μ₀) (scaleLaw s μ₀)`
coincides with its distribution under `twoRegimeProductLaw n l μ₀ μ₀`. -/
theorem hasLaw_twoRegimeAnsariBradleyZStat_scaleLaw_eq {n l : ℕ} (hl : l ≤ n)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] {s : ℝ} (hs : 0 < s) :
    (twoRegimeProductLaw n l (scaleLaw s μ₀) (scaleLaw s μ₀)).map
        (twoRegimeAnsariBradleyZStat l n) =
      (twoRegimeProductLaw n l μ₀ μ₀).map (twoRegimeAnsariBradleyZStat l n) := by
  have hscale_eq :
      (fun x : Fin n → ℝ ↦ fun i ↦ (if i.val < l then s else s) * x i) =
        fun x : Fin n → ℝ ↦ fun i ↦ s * x i := by
    ext x i; simp
  rw [twoRegimeProductLaw_scaleLaw_eq_map, hscale_eq,
    Measure.map_map (measurable_twoRegimeAnsariBradleyZStat l n) (by fun_prop)]
  have hHom := (isTwoRegimeSample_twoRegimeProductLaw hl μ₀ μ₀).isHomogeneousSample_of_eq rfl
  have hinj : ∀ᵐ x ∂twoRegimeProductLaw n l μ₀ μ₀, Function.Injective x :=
    ae_injective_of_iIndepFun_noAtoms hHom.iIndepFun hHom.hasLaw
  refine Measure.map_congr (hinj.mono fun x hx ↦ ?_)
  exact twoRegimeAnsariBradleyZStat_const_mul_of_injective hx hs.ne'

/-- Null asymptotic standard normality $\mathcal{N}(0, 1)$ of `twoRegimeAnsariBradleyZStat` when
both the pre-break sample size `l k` and post-break sample size `n k - l k` tend to $\infty$ under
atomless homogeneous null laws. -/
theorem tendstoInDistribution_twoRegimeAnsariBradleyZStat
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {n l : ℕ → ℕ} {X : ∀ k, Fin (n k) → Ω k → ℝ} {μ : ℕ → Measure ℝ}
    [∀ k, NullSingletonClass (μ k)]
    (hX : ∀ k, IsHomogeneousSample (X k) (μ k) (P k))
    (hl : ∀ k, l k ≤ n k) (hl_top : Tendsto l atTop atTop)
    (hnl_top : Tendsto (fun k ↦ n k - l k) atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution (fun k ω ↦ twoRegimeAnsariBradleyZStat (l k) (n k) (fun i ↦ X k i ω))
      atTop W P P' := by
  have h_eq :
      (fun k ω ↦ twoRegimeAnsariBradleyZStat (l k) (n k) (fun i ↦ X k i ω)) =
      fun k ω ↦ ansariBradleyZStat (l k) (n k - l k)
        (fun i ↦ castBreakTuple (hl k) (fun j ↦ X k j ω) i) := by
    ext k ω; exact twoRegimeAnsariBradleyZStat_of_le (hl k) _
  rw [h_eq]
  exact tendstoInDistribution_ansariBradleyZStat_of_iIndepFun_noAtoms hl_top hnl_top
    (fun k ↦ (hX k).iIndepFun.precomp (Fin.cast_injective (Nat.add_sub_of_le (hl k))))
    (fun k i ↦ (hX k).hasLaw _) hW

/-- Uniform Kolmogorov–Smirnov convergence of the cumulative distribution function of
`twoRegimeAnsariBradleyZStat` to $\Phi$ under atomless homogeneous null laws as `l k → ∞` and
`n k - l k → ∞`. -/
theorem tendsto_sSup_abs_measureReal_twoRegimeAnsariBradleyZStat_le_sub_cdf
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {n l : ℕ → ℕ} {X : ∀ k, Fin (n k) → Ω k → ℝ} {μ : ℕ → Measure ℝ}
    [∀ k, NullSingletonClass (μ k)]
    (hX : ∀ k, IsHomogeneousSample (X k) (μ k) (P k))
    (hl : ∀ k, l k ≤ n k) (hl_top : Tendsto l atTop atTop)
    (hnl_top : Tendsto (fun k ↦ n k - l k) atTop atTop) :
    Tendsto
      (fun k ↦ sSup (Set.range fun t : ℝ ↦
        |(P k).real {ω | twoRegimeAnsariBradleyZStat (l k) (n k) (fun i ↦ X k i ω) ≤ t} -
          cdf (gaussianReal 0 1) t|))
      atTop (𝓝 0) := by
  have h_eq : ∀ k (t : ℝ),
      {ω | twoRegimeAnsariBradleyZStat (l k) (n k) (fun i ↦ X k i ω) ≤ t} =
      {ω | ansariBradleyZStat (l k) (n k - l k)
        (fun i ↦ castBreakTuple (hl k) (fun j ↦ X k j ω) i) ≤ t} := fun k t ↦ by
    ext ω
    change twoRegimeAnsariBradleyZStat (l k) (n k) (fun i ↦ X k i ω) ≤ t ↔ _
    rw [twoRegimeAnsariBradleyZStat_of_le (hl k)]
    rfl
  simp_rw [h_eq]
  exact tendsto_sSup_abs_measureReal_ansariBradleyZStat_le_sub_cdf_of_iIndepFun_noAtoms
    hl_top hnl_top
    (fun k ↦ (hX k).iIndepFun.precomp (Fin.cast_injective (Nat.add_sub_of_le (hl k))))
    (fun k i ↦ (hX k).hasLaw _)

/-- Asymptotic Type I error calibration of the two-sided Ansari–Bradley $p$-value under atomless
homogeneous null laws: for every nominal level `α ∈ (0, 1)`, the rejection probability converges to
`α` as `l k → ∞` and `n k - l k → ∞`. -/
theorem tendsto_measureReal_twoRegimeAnsariBradleyTwoSidedPValue_le
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {n l : ℕ → ℕ} {X : ∀ k, Fin (n k) → Ω k → ℝ} {μ : ℕ → Measure ℝ}
    [∀ k, NullSingletonClass (μ k)]
    (hX : ∀ k, IsHomogeneousSample (X k) (μ k) (P k))
    (hl : ∀ k, l k ≤ n k) (hl_top : Tendsto l atTop atTop)
    (hnl_top : Tendsto (fun k ↦ n k - l k) atTop atTop)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun k ↦ (P k).real {ω | twoRegimeAnsariBradleyTwoSidedPValue (l k) (n k)
        (fun i ↦ X k i ω) ≤ α})
      atTop (𝓝 α) := by
  have h_eq : ∀ k,
      {ω | twoRegimeAnsariBradleyTwoSidedPValue (l k) (n k) (fun i ↦ X k i ω) ≤ α} =
      {ω | ansariBradleyTwoSidedPValue (l k) (n k - l k)
        (fun i ↦ castBreakTuple (hl k) (fun j ↦ X k j ω) i) ≤ α} := fun k ↦ by
    ext ω
    change twoRegimeAnsariBradleyTwoSidedPValue (l k) (n k) (fun i ↦ X k i ω) ≤ α ↔ _
    rw [twoRegimeAnsariBradleyTwoSidedPValue_of_le (hl k)]
    rfl
  simp_rw [h_eq]
  exact tendsto_measureReal_ansariBradleyTwoSidedPValue_le_of_iIndepFun_noAtoms
    hl_top hnl_top
    (fun k ↦ (hX k).iIndepFun.precomp (Fin.cast_injective (Nat.add_sub_of_le (hl k))))
    (fun k i ↦ (hX k).hasLaw _) hα

/-- Asymptotic Type I error calibration of the lower-tail Ansari–Bradley $p$-value $\Phi(W^*)$
under atomless homogeneous null laws as `l k → ∞` and `n k - l k → ∞`. -/
theorem tendsto_measureReal_twoRegimeAnsariBradleyLeftPValue_le
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {n l : ℕ → ℕ} {X : ∀ k, Fin (n k) → Ω k → ℝ} {μ : ℕ → Measure ℝ}
    [∀ k, NullSingletonClass (μ k)]
    (hX : ∀ k, IsHomogeneousSample (X k) (μ k) (P k))
    (hl : ∀ k, l k ≤ n k) (hl_top : Tendsto l atTop atTop)
    (hnl_top : Tendsto (fun k ↦ n k - l k) atTop atTop)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun k ↦ (P k).real {ω | twoRegimeAnsariBradleyLeftPValue (l k) (n k)
        (fun i ↦ X k i ω) ≤ α})
      atTop (𝓝 α) := by
  have h_eq : ∀ k,
      {ω | twoRegimeAnsariBradleyLeftPValue (l k) (n k) (fun i ↦ X k i ω) ≤ α} =
      {ω | ansariBradleyLeftPValue (l k) (n k - l k)
        (fun i ↦ castBreakTuple (hl k) (fun j ↦ X k j ω) i) ≤ α} := fun k ↦ by
    ext ω
    change twoRegimeAnsariBradleyLeftPValue (l k) (n k) (fun i ↦ X k i ω) ≤ α ↔ _
    rw [twoRegimeAnsariBradleyLeftPValue_of_le (hl k)]
    rfl
  simp_rw [h_eq]
  exact tendsto_measureReal_ansariBradleyLeftPValue_le_of_iIndepFun_noAtoms
    hl_top hnl_top
    (fun k ↦ (hX k).iIndepFun.precomp (Fin.cast_injective (Nat.add_sub_of_le (hl k))))
    (fun k i ↦ (hX k).hasLaw _) hα

end NullTheoryAndScaleInvariance

/-! ### End-to-end scale-break synthesis and Section 3 simulation benchmarks -/

section SynthesisAndBenchmarks

/-- Unified scale-break synthesis theorem: for any base probability measure `μ₀` with finite first
absolute moment (`Integrable id μ₀`) and positive scales `sT, sY > 0` on `n` observations with
interior knot `2 ≤ l` and `l < n`:
1. The empirical median-deviation process $V_j$ is $L^1$-integrable at every prefix `j`.
2. The population-centered expectation $\mathbb{E}[V_j^{(0)}]$ follows the continuous single-knot
   MARS hockey-stick model with knot `l`, left slope `sT * E|U₀|`, and right slope `sY * E|U₀|`.
3. When `sT ≠ sY` and `∫ x, |x| ∂μ₀ > 0`, the MARS single-knot least-squares criterion uniquely
   identifies the true change point `k = l` (`marsKnotMinRSS = 0 ↔ k = l`).
4. When `sT = sY` (null hypothesis $H_0$) and `μ₀` is atomless, the Ansari–Bradley statistic
   `twoRegimeAnsariBradleyZStat l n id` is scale-free with exact mean `0` and exact variance `1`. -/
theorem scaleBreak_end_to_end_synthesis {n l : ℕ} (hl2 : 2 ≤ l) (hln : l < n)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hint₀ : Integrable (id : ℝ → ℝ) μ₀)
    {sT sY : ℝ} (hsT : 0 < sT) (hsY : 0 < sY) :
    let μT := scaleLaw sT μ₀
    let μY := scaleLaw sY μ₀
    let P := twoRegimeProductLaw n l μT μY
    let m₀ := ∫ x, |x| ∂μ₀
    let β₀ := (l : ℝ) * (sT * m₀)
    let β₁ := sY * m₀
    let β₂ := -(sT * m₀)
    have : NeZero n := ⟨by omega⟩
    (∀ j : ℕ, Integrable (fun x : Fin n → ℝ ↦ cumAbsDevMedian x j) P) ∧
      (∀ j ≤ n, (∫ x : Fin n → ℝ, cumAbsDevCenter 0 x j ∂P) = marsKnotModel β₀ β₁ β₂ l j) ∧
      (sT ≠ sY → 0 < m₀ → ∀ k : ℕ,
        marsKnotMinRSS (fun i : Fin n ↦ ∫ x : Fin n → ℝ, cumAbsDevCenter 0 x (i.val + 1) ∂P) k = 0 ↔
          k = l) ∧
      (sT = sY → ∀ [NullSingletonClass μ₀],
        (∫ x : Fin n → ℝ, twoRegimeAnsariBradleyZStat l n x ∂P) = 0 ∧
        variance (fun x : Fin n → ℝ ↦ twoRegimeAnsariBradleyZStat l n x) P = 1) := by
  intro μT μY P m₀ β₀ β₁ β₂
  have : NeZero n := ⟨by omega⟩
  have hl : l ≤ n := by omega
  have hSample : IsTwoRegimeSample (fun i (x : Fin n → ℝ) ↦ x i) l μT μY P :=
    isTwoRegimeSample_twoRegimeProductLaw hl μT μY
  have hintT : Integrable (id : ℝ → ℝ) μT := by
    dsimp only [μT]
    rw [scaleLaw_def, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
    exact hint₀.const_mul sT
  have hintY : Integrable (id : ℝ → ℝ) μY := by
    dsimp only [μY]
    rw [scaleLaw_def, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
    exact hint₀.const_mul sY
  have habsT : (∫ x, |x - 0| ∂μT) = sT * m₀ := by
    simp only [sub_zero, μT, scaleLaw_def]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [abs_mul, abs_of_pos hsT, integral_const_mul, m₀]
  have habsY : (∫ x, |x - 0| ∂μY) = sY * m₀ := by
    simp only [sub_zero, μY, scaleLaw_def]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [abs_mul, abs_of_pos hsY, integral_const_mul, m₀]
  refine ⟨hSample.integrable_cumAbsDevMedian hintT hintY, ?_, ?_, ?_⟩
  · intro j hj
    have hmain := hSample.integral_cumAbsDevCenter_eq_marsKnotModel hintT hintY 0 hj
    rw [habsT, habsY] at hmain
    exact hmain
  · intro hne hm₀ k
    have hdiff : (∫ x, |x - 0| ∂μT) ≠ (∫ x, |x - 0| ∂μY) := by
      rw [habsT, habsY]
      intro h
      exact hne (mul_right_cancel₀ hm₀.ne' h)
    exact hSample.marsKnotMinRSS_integral_cumAbsDevCenter_eq_zero_iff
      hintT hintY 0 hl2 hln hdiff
  · intro heq inst
    have hHom : IsHomogeneousSample (fun i (x : Fin n → ℝ) ↦ x i) μT P := by
      rw [isHomogeneousSample_iff]
      refine ⟨hSample.iIndepFun, fun i ↦ ?_⟩
      rcases lt_or_ge i.val l with hi | hi
      · exact hSample.hasLaw_of_lt i hi
      · simpa only [μT, μY, heq] using hSample.hasLaw_of_le i hi
    have hno : NullSingletonClass μT := noAtoms_scaleLaw μ₀ hsT.ne'
    exact ⟨hHom.integral_twoRegimeAnsariBradleyZStat hl,
      hHom.variance_twoRegimeAnsariBradleyZStat (by omega) (by omega) (by omega)⟩

/-- Section 3 Gaussian simulation benchmark (`n = 1800`, `l = 800`, pre-break $\mathcal{N}(0, 2)$
with variance `4`, post-break $\mathcal{N}(0, 4)$ with variance `16`): verifies joint
non-vacuity of the two-regime model, exact broken-line expectations for $V_j^{(0)}$, and unique
change-point identifiability at $k = 800$. -/
theorem gaussian_scaleBreak_benchmark_1800_800 :
    let μT := gaussianReal 0 4
    let μY := gaussianReal 0 16
    let P := twoRegimeProductLaw 1800 800 μT μY
    IsProbabilityMeasure P ∧
      NullSingletonClass μT ∧
      NullSingletonClass μY ∧
      μT ≠ μY ∧
      (∀ j : ℕ, Integrable (fun x : Fin 1800 → ℝ ↦ cumAbsDevMedian x j) P) ∧
      (∀ j ≤ 1800, (∫ x : Fin 1800 → ℝ, cumAbsDevCenter 0 x j ∂P) =
        marsKnotModel (800 * ∫ u, |u| ∂μT) (∫ u, |u| ∂μY) (-(∫ u, |u| ∂μT)) 800 j) ∧
      (∀ k : ℕ,
        marsKnotMinRSS (fun i : Fin 1800 ↦ ∫ x : Fin 1800 → ℝ, cumAbsDevCenter 0 x (i.val + 1) ∂P)
          k = 0 ↔ k = 800) := by
  intro μT μY P
  have hintT : Integrable (id : ℝ → ℝ) μT := integrable_id_gaussianReal 0 4
  have hintY : Integrable (id : ℝ → ℝ) μY := integrable_id_gaussianReal 0 16
  have hSample : IsTwoRegimeSample (fun i (x : Fin 1800 → ℝ) ↦ x i) 800 μT μY P :=
    isTwoRegimeSample_twoRegimeProductLaw (by omega) μT μY
  have hne : μT ≠ μY := by
    intro heq
    have hv := congrArg (fun ν : Measure ℝ ↦ variance (fun x : ℝ ↦ x) ν) heq
    dsimp only [μT, μY] at hv
    rw [variance_fun_id_gaussianReal, variance_fun_id_gaussianReal] at hv
    norm_num at hv
  have hscale : μY = scaleLaw 2 μT := by
    dsimp only [μT, μY]
    rw [scaleLaw_def, gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr 1
    ext
    norm_num
  have hdiff : (∫ u, |u - 0| ∂μT) ≠ (∫ u, |u - 0| ∂μY) := by
    simp only [sub_zero]
    rw [hscale, scaleLaw_def, integral_map (by fun_prop) (by fun_prop)]
    simp only [abs_mul, Nat.abs_ofNat, integral_const_mul]
    intro h
    have h0 : (∫ u, |u| ∂μT) = 0 := by linarith
    have hae : (fun u : ℝ ↦ |u|) =ᵐ[μT] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hintT.norm).mp h0
    have h0_eq : (fun u : ℝ ↦ u) =ᵐ[μT] 0 := hae.mono fun u hu ↦ abs_eq_zero.mp hu
    have hvar0 : variance (fun u : ℝ ↦ u) μT = 0 := by
      rw [variance_congr h0_eq]
      simp
    dsimp only [μT] at hvar0
    rw [variance_fun_id_gaussianReal] at hvar0
    norm_num at hvar0
  refine ⟨inferInstance, noAtoms_gaussianReal_of_pos (by norm_num),
    noAtoms_gaussianReal_of_pos (by norm_num), hne,
    hSample.integrable_cumAbsDevMedian hintT hintY,
    fun j hj ↦ ?_,
    fun k ↦ ?_⟩
  · simpa using hSample.integral_cumAbsDevCenter_eq_marsKnotModel hintT hintY 0 hj
  · exact hSample.marsKnotMinRSS_integral_cumAbsDevCenter_eq_zero_iff
      hintT hintY 0 (by omega) (by omega) hdiff

/-- Section 3 Table 1 permuted heavy-tailed null benchmark (`n = 1800`, first half
$\mathcal{S}(1.8, 0, 1, 0)$, second half $\mathcal{S}(1.9, 0, 1, 0)$, randomly permuted by an
independent uniform permutation $\sigma \sim \mathrm{Unif}(\mathfrak{S}_{1800})$): restores exact
uniform tuple rank law and exact mean `0` and variance `1` of `twoRegimeAnsariBradleyZStat`. -/
theorem permuted_stable_null_benchmark_1800 :
    let μ₁ := TauCeti.Probability.stableMeasure 1.8 0 1 0
    let μ₂ := TauCeti.Probability.stableMeasure 1.9 0 1 0
    let PX := twoRegimeProductLaw 1800 900 μ₁ μ₂
    let P := PX.prod (Equiv.Perm.uniformMeasure (Fin 1800))
    IsProbabilityMeasure P ∧
      HasLaw (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦ tupleRank (ω.1 ∘ ω.2))
        (Equiv.Perm.uniformMeasure (Fin 1800)) P ∧
      (∫ ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800),
        twoRegimeAnsariBradleyZStat 900 1800 (ω.1 ∘ ω.2) ∂P) = 0 ∧
      variance (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦
        twoRegimeAnsariBradleyZStat 900 1800 (ω.1 ∘ ω.2)) P = 1 := by
  intro μ₁ μ₂ PX P
  have hα₁ : (1.8 : ℝ) ∈ Set.Ioc 0 2 := by norm_num
  have hα₂ : (1.9 : ℝ) ∈ Set.Ioc 0 2 := by norm_num
  have hβ : |(0 : ℝ)| ≤ 1 := by norm_num
  let _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα₁ hβ 1 0
  let _ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure hα₂ hβ 1 0
  have _ : NullSingletonClass μ₁ := noAtoms_stableMeasure_of_pos hα₁ hβ (by norm_num)
  have _ : NullSingletonClass μ₂ := noAtoms_stableMeasure_of_pos hα₂ hβ (by norm_num)
  have _ : ∀ i : Fin 1800, NullSingletonClass (twoRegimeRegimeLaw 900 μ₁ μ₂ i) := fun i ↦ by
    by_cases hi : i.val < 900
    · rw [twoRegimeRegimeLaw_of_lt _ _ hi]; infer_instance
    · rw [twoRegimeRegimeLaw_of_le _ _ (not_lt.mp hi)]; infer_instance
  have hS := isTwoRegimeSample_twoRegimeProductLaw (n := 1800) (l := 900) (by omega) μ₁ μ₂
  have hinj : ∀ᵐ x ∂PX, Function.Injective x :=
    ae_injective_of_iIndepFun_noAtoms (μ := twoRegimeRegimeLaw 900 μ₁ μ₂) hS.iIndepFun
      fun i ↦ by
        rcases lt_or_ge i.val 900 with hi | hi
        · rw [twoRegimeRegimeLaw_of_lt _ _ hi]; exact hS.hasLaw_of_lt i hi
        · rw [twoRegimeRegimeLaw_of_le _ _ hi]; exact hS.hasLaw_of_le i hi
  have hF_meas : Measurable
      (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦ tupleRank (ω.1 ∘ ω.2)) := by
    refine measurable_tupleRank.comp (Measurable.of_eval fun i ↦ ?_)
    have heq : (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦ ω.1 (ω.2 i)) =
        fun ω ↦ ∑ r : Fin 1800,
          {p : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) | p.2 i = r}.indicator
            (fun p ↦ p.1 r) ω := by
      ext ω
      simp [Set.indicator]
    change Measurable (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦ ω.1 (ω.2 i))
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
    refine ((measurable_pi_apply r).comp measurable_fst).indicator ?_
    exact measurableSet_eq_fun
      ((measurable_of_countable fun σ : Equiv.Perm (Fin 1800) ↦ σ i).comp measurable_snd)
      measurable_const
  have hrank : HasLaw (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦ tupleRank (ω.1 ∘ ω.2))
      (Equiv.Perm.uniformMeasure (Fin 1800)) P := by
    let F : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) → Equiv.Perm (Fin 1800) :=
      fun ω ↦ tupleRank (ω.1 ∘ ω.2)
    refine ⟨hF_meas.aemeasurable, Measure.ext_of_singleton fun ρ ↦ ?_⟩
    change P.map F {ρ} = Equiv.Perm.uniformMeasure (Fin 1800) {ρ}
    rw [Measure.map_apply hF_meas MeasurableSet.of_discrete,
      Measure.prod_apply (hF_meas MeasurableSet.of_discrete)]
    have hslice : ∀ᵐ x ∂PX,
        Equiv.Perm.uniformMeasure (Fin 1800) (Prod.mk x ⁻¹' (F ⁻¹' {ρ})) =
          ((1800 : ℕ).factorial : ℝ≥0∞)⁻¹ :=
      hinj.mono fun x hx ↦ by
        have hset : Prod.mk x ⁻¹' (F ⁻¹' {ρ}) = {(tupleRank x)⁻¹ * ρ} := by
          ext τ
          change tupleRank (x ∘ τ) = ρ ↔ τ = (tupleRank x)⁻¹ * ρ
          rw [tupleRank_comp_perm_of_injective hx τ]
          exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
        rw [hset, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
    rw [lintegral_congr_ae hslice, lintegral_const, measure_univ, mul_one,
      Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  have hstat_eq :
      (fun ω : (Fin 1800 → ℝ) × Equiv.Perm (Fin 1800) ↦
        twoRegimeAnsariBradleyZStat 900 1800 (ω.1 ∘ ω.2)) =
      fun ω ↦ ansariBradleyZStat 900 900 (ω.1 ∘ ω.2) := by
    ext ω
    rw [twoRegimeAnsariBradleyZStat_of_le (by omega)]
    rfl
  refine ⟨inferInstance, hrank, ?_, ?_⟩
  · rw [hstat_eq]
    exact integral_ansariBradleyZStat_of_hasLaw_uniformMeasure (by omega) hrank
  · rw [hstat_eq]
    exact variance_ansariBradleyZStat_of_hasLaw_uniformMeasure
      (by omega) (by omega) (by omega) hrank

end SynthesisAndBenchmarks

end Papers.arxiv_1605_08667
