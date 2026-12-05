module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova,
"Multivariate compounds with equal number of summands", arXiv:1612.02978 (v1),
https://arxiv.org/abs/1612.02978. Original paper copyright (c) 2016 Pavlina K. Jordanova,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1612_02978.GeneralMoments
public import Papers.arxiv_1612_02978.MultinomialPgf

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Moments, Correlations, and Comparative Statics of Multinomial Compound Sums

This module specializes the univariate marginal, dispersion, pairwise correlation, and
dispersion-monotonicity theory of `arXiv:1612.02978v1` (Section 3.1, Theorem 2 items 4–5, and
Section 4 comparative remarks) to independent multinomial summands
$Y_m \sim \mathrm{Mn}(s; p_1, \dots, p_k)$:

1. **Univariate coordinate marginals and dispersion** (Eq. (26), Eq. (27),
   Eq. (28), Theorem 2 item 4): series and binomial-mixture representations of coordinate
   PMFs, Wald expectation $E[X_{i,N}] = s p_i E[N]$, marginal variance
   $\mathrm{Var}(X_{i,N}) = s p_i (s p_i \mathrm{Var}(N) + (1 - p_i) E[N])$, and Fisher dispersion
   index $\mathrm{FI}(X_{i,N}) = 1 + p_i (s \mathrm{FI}(N) - 1)$.
2. **Pairwise covariance, Pearson correlation, and signed Fisher-index formula**
   (Eq. (32), Eq. (33), Theorem 2 item 5): covariance
   $\mathrm{cov}(X_{i,N}, X_{j,N}) = s p_i p_j (-E[N] + s \mathrm{Var}(N))$, moment-level
   correlation formula, exact unsigned Fisher-index formula when $s\,\mathrm{FI}(N) \ge 1$, general
   signed formula for all dispersion regimes, and a concrete subdispersed
   $\mathrm{Bin}(2, 1/2)$–$\mathrm{Mn}(1; 1/2, 1/2)$ counterexample showing
   $\mathrm{cor}(X_{0,N}, X_{1,N}) = -1/3 < 0 < 1/3$ when $s\,\mathrm{FI}(N) = 1/2 < 1$.
3. **Comparative statics** (Section 4, lines 701–702): strict increase of $\mathrm{FI}(X_{i,N})$ in
   $\mathrm{FI}(N)$ and in the multinomial trial count $s$.

## Main declarations

* `prob_equalCompoundSum_multinomial_coord_eq_tsum`,
  `prob_equalCompoundSum_multinomial_coord_eq_zero`,
  `prob_equalCompoundSum_multinomial_coord_eq_tsum_choose`: univariate coordinate PMF formulas
  (Eq. (26), Eq. (27)).
* `integral_equalCompoundSum_multinomial_coord`,
  `variance_equalCompoundSum_multinomial_coord`,
  `fisherIndex_equalCompoundSum_multinomial_coord`: mean, variance, and Fisher index
  (Eq. (28)).
* `covariance_equalCompoundSum_multinomial_coords`,
  `pearsonCorr_equalCompoundSum_multinomial_coords`,
  `pearsonCorr_equalCompoundSum_multinomial_coords_eq_fisherIndex_of_one_le`,
  `pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex`,
  `correlationCMnFI_subdispersion_counterexample`: covariance, Pearson correlation
  (Eq. (32)), signed/unsigned Fisher-index representation
  (Eq. (33)), and subdispersion counterexample.
* `fisherIndex_equalCompoundSum_multinomial_coord_lt_of_count_lt`,
  `fisherIndex_equalCompoundSum_multinomial_coord_lt_of_trials_lt`: comparative statics in
  $\mathrm{FI}(N)$ and $s$ (Section 4).

## Source correspondence

* `Pliska2016.tex`, Section 3.1, Theorem 2, item 4 (Eq. (26), Eq. (27),
  Eq. (28), lines 332–353): `prob_equalCompoundSum_multinomial_coord_eq_tsum`,
  `prob_equalCompoundSum_multinomial_coord_eq_zero`,
  `prob_equalCompoundSum_multinomial_coord_eq_tsum_choose`,
  `integral_equalCompoundSum_multinomial_coord`,
  `variance_equalCompoundSum_multinomial_coord`,
  `fisherIndex_equalCompoundSum_multinomial_coord`.
* `Pliska2016.tex`, Section 3.1, Theorem 2, item 5 (Eq. (32),
  Eq. (33), lines 369–373): `covariance_equalCompoundSum_multinomial_coords`,
  `pearsonCorr_equalCompoundSum_multinomial_coords`,
  `pearsonCorr_equalCompoundSum_multinomial_coords_eq_fisherIndex_of_one_le`,
  `pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex`,
  `correlationCMnFI_subdispersion_counterexample`.
* `Pliska2016.tex`, Section 4 (lines 701–702):
  `fisherIndex_equalCompoundSum_multinomial_coord_lt_of_count_lt`,
  `fisherIndex_equalCompoundSum_multinomial_coord_lt_of_trials_lt`.

## Formalization notes

* `Pliska2016.tex` (`arXiv:1612.02978v1`), Section 3.1, Eq. (33) (line 373):
  expresses $\mathrm{cor}(X_{i,N}, X_{j,N})$ as the nonnegative square root
  $\sqrt{((\mathrm{FI}\,X_{i,N} - 1)(\mathrm{FI}\,X_{j,N} - 1)) / (\mathrm{FI}\,X_{i,N}\,
  \mathrm{FI}\,X_{j,N})}$. Because $\mathrm{FI}\,X_{r,N} - 1 = p_r (s\,\mathrm{FI}\,N - 1)$, the
  numerator product $(s\,\mathrm{FI}\,N - 1)^2 p_i p_j$ is nonnegative even when
  $s\,\mathrm{FI}\,N < 1$, whereas $\mathrm{cor}(X_{i,N}, X_{j,N})$ has the sign of
  $s\,\mathrm{FI}\,N - 1$. Thus Eq. (33) holds verbatim when
  $s\,\mathrm{FI}\,N \ge 1$
  (`pearsonCorr_equalCompoundSum_multinomial_coords_eq_fisherIndex_of_one_le`),
  carries a factor $\mathrm{sign}(s\,\mathrm{FI}\,N - 1)$ in general
  (`pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex`), and fails for
  $N \sim \mathrm{Bin}(2, 1/2)$, $s = 1$, $p = (1/2, 1/2)$ where
  $\mathrm{cor}(X_{0,N}, X_{1,N}) = -1/3 < 0 < 1/3$
  (`correlationCMnFI_subdispersion_counterexample`).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1612_02978

/-! ### 1. Private Helpers for Multinomial Moments -/

section PrivateHelpers

private lemma measureReal_eq_map_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) (b : β) :
    μ.real {ω | f ω = b} = (μ.map f).real {b} := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hf (measurableSet_singleton b)]
  rfl

private lemma identDistrib_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Y : ℕ → Ω → α} {ν : Measure α}
    (hY_law : ∀ m, HasLaw (Y m) ν P) (m : ℕ) :
    IdentDistrib (Y m) (Y 0) P P :=
  ⟨(hY_law m).aemeasurable, (hY_law 0).aemeasurable,
    (hY_law m).map_eq.trans (hY_law 0).map_eq.symm⟩

private lemma integral_natCast_pos_of_variance_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℕ}
    (hZ_Lp : MemLp (fun ω ↦ (Z ω : ℝ)) 2 P)
    (hVZ : 0 < Var[fun ω ↦ (Z ω : ℝ); P]) :
    0 < ∫ ω, (Z ω : ℝ) ∂P := by
  have hnonneg : 0 ≤ ∫ ω, (Z ω : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  refine hnonneg.lt_of_ne' fun hzero ↦ ?_
  have hae : (fun ω ↦ (Z ω : ℝ)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _)
      (hZ_Lp.integrable one_le_two)).mp hzero
  have hV0 : Var[fun ω ↦ (Z ω : ℝ); P] = 0 := by
    rw [variance_congr hae]
    simp
  exact hVZ.ne' hV0

private lemma memLp_two_multinomial_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι} [Fintype ι]
    (hY : HasLaw Y (TauCeti.Probability.multinomialMeasure s p) P) (i : ι) :
    MemLp (fun ω ↦ (Y ω i : ℝ)) 2 P := by
  let g : (ι → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  have hg : Measurable g := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hν : MemLp g 2 (TauCeti.Probability.multinomialMeasure s p) := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_multinomialMeasure _ s p
  rw [← hY.map_eq] at hν
  exact (memLp_map_measure_iff hg.aestronglyMeasurable hY.aemeasurable).mp hν

private lemma integral_multinomial_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι} [Fintype ι]
    (hY : HasLaw Y (TauCeti.Probability.multinomialMeasure s p) P) (i : ι) :
    ∫ ω, (Y ω i : ℝ) ∂P = (s : ℝ) * (p.weights i : ℝ) := by
  let g : (ι → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  have hg : Measurable g := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hpull := hY.integral_comp (f := g) hg.aestronglyMeasurable
  dsimp only [Function.comp_def, g] at hpull
  rw [hpull, TauCeti.Probability.integral_cast_apply_multinomialMeasure]

private lemma variance_multinomial_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι} [Fintype ι]
    (hY : HasLaw Y (TauCeti.Probability.multinomialMeasure s p) P) (i : ι) :
    Var[fun ω ↦ (Y ω i : ℝ); P] = (s : ℝ) * (p.weights i : ℝ) * (1 - (p.weights i : ℝ)) := by
  let g : (ι → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  have hg : Measurable g := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hpull := hY.covariance_fun_comp (f := g) (g := g) hg.aemeasurable hg.aemeasurable
  dsimp only [Function.comp_def, g] at hpull
  rw [← covariance_self (memLp_two_multinomial_coord hY i).aemeasurable, hpull,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  simp only [↓reduceIte]
  ring

private lemma covariance_multinomial_coords_of_ne {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι} [Fintype ι]
    (hY : HasLaw Y (TauCeti.Probability.multinomialMeasure s p) P) {i j : ι} (hij : i ≠ j) :
    cov[fun ω ↦ (Y ω i : ℝ), fun ω ↦ (Y ω j : ℝ); P] =
      -(s : ℝ) * (p.weights i : ℝ) * (p.weights j : ℝ) := by
  let gi : (ι → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  let gj : (ι → ℕ) → ℝ := fun k ↦ (k j : ℝ)
  have hmi : Measurable gi := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hmj : Measurable gj := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply j)
  have hpull := hY.covariance_fun_comp (f := gi) (g := gj) hmi.aemeasurable hmj.aemeasurable
  dsimp only [Function.comp_def, gi, gj] at hpull
  rw [hpull, TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  simp only [hij, ↓reduceIte]
  ring

private lemma fisherIndex_multinomial_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι} [Fintype ι]
    (hY : HasLaw Y (TauCeti.Probability.multinomialMeasure s p) P) (i : ι)
    (hs : 0 < s) (hpi : 0 < (p.weights i : ℝ)) :
    fisherIndex (fun ω ↦ (Y ω i : ℝ)) P = 1 - (p.weights i : ℝ) := by
  rw [fisherIndex_def, variance_multinomial_coord hY i, integral_multinomial_coord hY i]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpi_ne : (p.weights i : ℝ) ≠ 0 := hpi.ne'
  field_simp [hs_ne, hpi_ne]

end PrivateHelpers

/-! ### 2. Univariate Coordinate PMFs, Moments, and Fisher Index (Theorem 2, Item 4) -/

section UnivariateMarginals

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}

/-- **Univariate coordinate PMF series** (Eq. (26), Theorem 2, item 4):
`P(X_{i,N} = m) = (p_i^m / m!) * ∑' j, ((j + m)! / j!) * (1 - p_i)^j * P(s * N = j + m)`. -/
theorem prob_equalCompoundSum_multinomial_coord_eq_tsum [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) (m : ℕ) :
    P.real {ω | equalCompoundSum N Y ω i = m} =
      (((p.weights i : ℝ) ^ m) / (m.factorial : ℝ)) *
        ∑' j : ℕ, (((j + m).factorial : ℝ) / (j.factorial : ℝ)) *
          (1 - (p.weights i : ℝ)) ^ j * P.real {ω | s * N ω = j + m} := by
  let e : Unit ↪ ι := ⟨fun _ ↦ i, fun _ _ _ ↦ rfl⟩
  let x : Unit → ℕ := fun _ ↦ m
  have hset : {ω | equalCompoundSum N Y ω i = m} =
      {ω | ∀ u : Unit, equalCompoundSum N Y ω (e u) = x u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, e, x]
    exact ⟨fun h _ ↦ h, fun h ↦ h ()⟩
  rw [hset, prob_equalCompoundSum_multinomial_subvector hN hY_indep hY_law hNY e x]
  simp only [Fintype.prod_unique, Fintype.sum_unique]
  rfl

/-- **Univariate coordinate zero atom** (Eq. (27), case `m = 0`, Theorem 2, item 4):
`P(X_{i,N} = 0) = G_{sN}(1 - p_i)`. -/
theorem prob_equalCompoundSum_multinomial_coord_eq_zero [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) :
    P.real {ω | equalCompoundSum N Y ω i = 0} =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (1 - (p.weights i : ℝ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure s p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s p
  have hY0i : AEMeasurable (fun ω ↦ Y 0 ω i) P :=
    (measurable_pi_apply i).comp_aemeasurable (hY_law 0).aemeasurable
  have hmap_eq : P.map (fun ω ↦ Y 0 ω i) =
      (TauCeti.Probability.multinomialMeasure s p).map (fun k : ι → ℕ ↦ k i) := by
    rw [← (hY_law 0).map_eq]
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (hY_law 0).aemeasurable).symm
  rw [prob_equalCompoundSum_coord_eq_zero hN hY_indep (identDistrib_of_hasLaw hY_law) hNY,
    measureReal_eq_map_singleton hY0i 0, hmap_eq,
    TauCeti.Probability.map_eval_multinomialMeasure, measureReal_def, binomial_singleton,
    pgf_mul_const_left]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
    one_mul, Convexity.StdSimplex.coe_multinomialCellProbability]
  rw [ENNReal.toReal_ofReal
    (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)) _)]

/-- **Univariate coordinate PMF binomial mixture** (Eq. (27), case `m ≥ 1`, Theorem 2, item 4):
for `1 ≤ m`,
`P(X_{i,N} = m) = ∑' n, ((n + 1) * s).choose m * p_i^m * (1 - p_i)^((n + 1) * s - m) *`
`P(N = n + 1)`. -/
theorem prob_equalCompoundSum_multinomial_coord_eq_tsum_choose [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | equalCompoundSum N Y ω i = m} =
      ∑' n : ℕ, (((n + 1) * s).choose m : ℝ) *
        (p.weights i : ℝ) ^ m * (1 - (p.weights i : ℝ)) ^ ((n + 1) * s - m) *
        P.real {ω | N ω = n + 1} := by
  let ν := TauCeti.Probability.multinomialMeasure s p
  have : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s p
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have hlaw := hasLaw_equalCompoundSum_of_hasLaw hY_indep hY_law ⟨hN, rfl⟩ hNY
  have hcoord_meas : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) P :=
    (measurable_pi_apply i).comp_aemeasurable hlaw.aemeasurable
  have hpre_meas : MeasurableSet ((fun k : ι → ℕ ↦ k i) ⁻¹' {m}) :=
    (measurable_pi_apply i) (measurableSet_singleton m)
  rw [measureReal_eq_map_singleton hcoord_meas m,
    measureReal_def, Measure.map_apply_of_aemeasurable hcoord_meas (measurableSet_singleton m),
    show (fun ω ↦ equalCompoundSum N Y ω i) ⁻¹' {m} =
      (equalCompoundSum N Y) ⁻¹' ((fun k : ι → ℕ ↦ k i) ⁻¹' {m}) from rfl,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hpre_meas, hlaw.map_eq,
    compoundMeasure_def, ← measureReal_def,
    Measure.bind_apply_real Measurable.of_discrete.aemeasurable hpre_meas
      (Eventually.of_forall fun n ↦ measure_ne_top _ _)]
  have hint : Integrable (fun n : ℕ ↦ (ν.convolutionPower n).real ((fun k : ι → ℕ ↦ k i) ⁻¹' {m}))
      (P.map N) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_countable hint]
  have hterm : ∀ n : ℕ,
      (P.map N).real {n} • (ν.convolutionPower n).real ((fun k : ι → ℕ ↦ k i) ⁻¹' {m}) =
        ((n * s).choose m : ℝ) * (p.weights i : ℝ) ^ m *
          (1 - (p.weights i : ℝ)) ^ (n * s - m) * P.real {ω | N ω = n} := fun n ↦ by
    rw [smul_eq_mul]
    dsimp only [ν]
    have hmap_real : ((TauCeti.Probability.multinomialMeasure s p).convolutionPower n).real
          {ω : ι → ℕ | ω i = m} =
        (((TauCeti.Probability.multinomialMeasure s p).convolutionPower n).map
          (fun k : ι → ℕ ↦ k i)).real {m} :=
      measureReal_eq_map_singleton
        (μ := (TauCeti.Probability.multinomialMeasure s p).convolutionPower n)
        (measurable_pi_apply i).aemeasurable m
    change (P.map N).real {n} *
          ((TauCeti.Probability.multinomialMeasure s p).convolutionPower n).real
          {ω : ι → ℕ | ω i = m} = _
    rw [hmap_real, convolutionPower_multinomialMeasure,
      TauCeti.Probability.map_eval_multinomialMeasure, measureReal_eq_map_singleton hN n]
    simp only [measureReal_def, binomial_singleton]
    have hpi_nonneg : 0 ≤ (p.weights i : ℝ) := (p.weights i).coe_nonneg
    have hcomp_nonneg : 0 ≤ 1 - (p.weights i : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
    rw [Convexity.StdSimplex.coe_multinomialCellProbability,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hpi_nonneg _)) (pow_nonneg hcomp_nonneg _))]
    ring
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ ↦ ((n * s).choose m : ℝ) * (p.weights i : ℝ) ^ m *
      (1 - (p.weights i : ℝ)) ^ (n * s - m) * P.real {ω | N ω = n}) := by
    have hN_sum : Summable (fun n : ℕ ↦ P.real {ω | N ω = n}) := by
      simp_rw [measureReal_eq_map_singleton hN]
      simpa only [one_pow, mul_one] using
        (TauCeti.Probability.hasSum_pgf (P.map N) (t := 1) (by norm_num)).summable
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hN_sum
    · have hpi_nonneg : 0 ≤ (p.weights i : ℝ) := (p.weights i).coe_nonneg
      have hcomp_nonneg : 0 ≤ 1 - (p.weights i : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpi_nonneg _))
        (pow_nonneg hcomp_nonneg _)) measureReal_nonneg
    · have hbin_le : ((n * s).choose m : ℝ) * (p.weights i : ℝ) ^ m *
          (1 - (p.weights i : ℝ)) ^ (n * s - m) ≤ 1 := by
        have hpi_nonneg : 0 ≤ (p.weights i : ℝ) := (p.weights i).coe_nonneg
        have hcomp_nonneg : 0 ≤ 1 - (p.weights i : ℝ) :=
          sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
        have h1 : ((n * s).choose m : ℝ) * (p.weights i : ℝ) ^ m *
            (1 - (p.weights i : ℝ)) ^ (n * s - m) =
            (binomial (n * s) (p.multinomialCellProbability i)).real {m} := by
          rw [measureReal_def, binomial_singleton,
            Convexity.StdSimplex.coe_multinomialCellProbability,
            ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg hpi_nonneg _)) (pow_nonneg hcomp_nonneg _))]
        rw [h1]
        exact measureReal_le_one
      exact mul_le_of_le_one_left measureReal_nonneg hbin_le
  rw [hsum.tsum_eq_zero_add]
  have hzero : ((0 * s).choose m : ℝ) * (p.weights i : ℝ) ^ m *
      (1 - (p.weights i : ℝ)) ^ (0 * s - m) * P.real {ω | N ω = 0} = 0 := by
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < m)]
  rw [hzero, zero_add]

/-- **Wald expectation of a multinomial compound coordinate** (Theorem 2, item 4):
`∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P = (s : ℝ) * (p.weights i : ℝ) * ∫ ω, (N ω : ℝ) ∂P`. -/
theorem integral_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι)
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P) :
    ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P =
      (s : ℝ) * (p.weights i : ℝ) * ∫ ω, (N ω : ℝ) ∂P := by
  have hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P :=
    (memLp_two_multinomial_coord (hY_law 0) i).integrable one_le_two
  rw [integral_equalCompoundSum_coord hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hN_int
      hYi_int,
    integral_multinomial_coord (hY_law 0) i]
  ring

/-- **Marginal variance of a multinomial compound coordinate** (Theorem 2, item 4):
`Var[X_{i,N}; P] = s * p_i * (s * p_i * Var[N; P] + (1 - p_i) * ∫ N ∂P)`. -/
theorem variance_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P] =
      (s : ℝ) * (p.weights i : ℝ) *
        ((s : ℝ) * (p.weights i : ℝ) * Var[fun ω ↦ (N ω : ℝ); P] +
          (1 - (p.weights i : ℝ)) * ∫ ω, (N ω : ℝ) ∂P) := by
  rw [variance_equalCompoundSum_coord hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hN_Lp
      (memLp_two_multinomial_coord (hY_law 0) i),
    integral_multinomial_coord (hY_law 0) i, variance_multinomial_coord (hY_law 0) i]
  ring

/-- **Fisher index of dispersion of a multinomial compound coordinate** (Eq. (28),
Theorem 2, item 4): for `0 < s`, `0 < p_i`, and `0 < ∫ N ∂P`,
`fisherIndex X_{i,N} P = 1 + p_i * (s * fisherIndex N P - 1)`. -/
theorem fisherIndex_equalCompoundSum_multinomial_coord [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hs : 0 < s) (hpi : 0 < (p.weights i : ℝ)) (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P) :
    fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P =
      1 + (p.weights i : ℝ) * ((s : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P - 1) := by
  have hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P := by
    rw [integral_multinomial_coord (hY_law 0) i]
    exact mul_pos (Nat.cast_pos.mpr hs) hpi
  rw [fisherIndex_equalCompoundSum_coord hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hN_Lp
      (memLp_two_multinomial_coord (hY_law 0) i) hEN hEYi,
    integral_multinomial_coord (hY_law 0) i,
    fisherIndex_multinomial_coord (hY_law 0) i hs hpi]
  ring

end UnivariateMarginals

/-! ### 3. Pairwise Covariance, Correlation, and Signed Fisher-Index Formula (Item 5) -/

section PairwiseCorrelation

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}

/-- **Pairwise coordinate covariance of a multinomial compound sum** (Theorem 2, item 5):
for `i ≠ j`, `cov[X_{i,N}, X_{j,N}; P] = s * p_i * p_j * (-E[N] + s * Var[N])`. -/
theorem covariance_equalCompoundSum_multinomial_coords [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    cov[fun ω ↦ (equalCompoundSum N Y ω i : ℝ),
        fun ω ↦ (equalCompoundSum N Y ω j : ℝ); P] =
      (s : ℝ) * (p.weights i : ℝ) * (p.weights j : ℝ) *
        (-(∫ ω, (N ω : ℝ) ∂P) + (s : ℝ) * Var[fun ω ↦ (N ω : ℝ); P]) := by
  rw [covariance_equalCompoundSum_coords hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hN_Lp
      (memLp_two_multinomial_coord (hY_law 0) i)
      (memLp_two_multinomial_coord (hY_law 0) j),
    integral_multinomial_coord (hY_law 0) i,
    integral_multinomial_coord (hY_law 0) j,
    covariance_multinomial_coords_of_ne (hY_law 0) hij]
  ring

/-- **Moment formula for the Pearson correlation of two multinomial compound coordinates**
(Eq. (32), Theorem 2, item 5). -/
theorem pearsonCorr_equalCompoundSum_multinomial_coords [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hs : 0 < s) (hpi : 0 < (p.weights i : ℝ)) (hpj : 0 < (p.weights j : ℝ))
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P =
      (Real.sqrt ((p.weights i : ℝ) * (p.weights j : ℝ)) *
          ((s : ℝ) * Var[fun ω ↦ (N ω : ℝ); P] - ∫ ω, (N ω : ℝ) ∂P)) /
        Real.sqrt
          (((s : ℝ) * (p.weights i : ℝ) * Var[fun ω ↦ (N ω : ℝ); P] +
              (∫ ω, (N ω : ℝ) ∂P) * (1 - (p.weights i : ℝ))) *
            ((s : ℝ) * (p.weights j : ℝ) * Var[fun ω ↦ (N ω : ℝ); P] +
              (∫ ω, (N ω : ℝ) ∂P) * (1 - (p.weights j : ℝ)))) := by
  rw [pearsonCorr_def,
    covariance_equalCompoundSum_multinomial_coords hN hY_indep hY_law hNY hij hN_Lp,
    variance_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY i hN_Lp,
    variance_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY j hN_Lp]
  set pi := (p.weights i : ℝ)
  set pj := (p.weights j : ℝ)
  set EN := ∫ ω, (N ω : ℝ) ∂P
  set VN := Var[fun ω ↦ (N ω : ℝ); P]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hVN_nonneg : 0 ≤ VN := variance_nonneg _ P
  have h1i : 0 ≤ 1 - pi := sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
  have h1j : 0 ≤ 1 - pj := sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one j)
  have hAi_nonneg : 0 ≤ (s : ℝ) * pi * VN + (1 - pi) * EN :=
    add_nonneg (mul_nonneg (mul_nonneg hs_pos.le hpi.le) hVN_nonneg) (mul_nonneg h1i hEN.le)
  have hAj_nonneg : 0 ≤ (s : ℝ) * pj * VN + (1 - pj) * EN :=
    add_nonneg (mul_nonneg (mul_nonneg hs_pos.le hpj.le) hVN_nonneg) (mul_nonneg h1j hEN.le)
  have hprod_eq : ((s : ℝ) * pi * ((s : ℝ) * pi * VN + (1 - pi) * EN)) *
      ((s : ℝ) * pj * ((s : ℝ) * pj * VN + (1 - pj) * EN)) =
      ((s : ℝ) ^ 2 * (pi * pj)) *
        (((s : ℝ) * pi * VN + EN * (1 - pi)) * ((s : ℝ) * pj * VN + EN * (1 - pj))) := by
    ring
  rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hs_pos.le hpi.le) hAi_nonneg),
    hprod_eq, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (mul_nonneg hpi.le hpj.le)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs_pos.le]
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hsq_ne : Real.sqrt (pi * pj) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hpi hpj)).ne'
  have hnum_eq : (s : ℝ) * pi * pj * (-EN + (s : ℝ) * VN) =
      (s : ℝ) * Real.sqrt (pi * pj) *
        (Real.sqrt (pi * pj) * ((s : ℝ) * VN - EN)) := by
    calc
      (s : ℝ) * pi * pj * (-EN + (s : ℝ) * VN)
        = (s : ℝ) * (pi * pj) * ((s : ℝ) * VN - EN) := by ring
      _ = (s : ℝ) * (Real.sqrt (pi * pj) * Real.sqrt (pi * pj)) * ((s : ℝ) * VN - EN) := by
            rw [Real.mul_self_sqrt (mul_nonneg hpi.le hpj.le)]
      _ = (s : ℝ) * Real.sqrt (pi * pj) *
            (Real.sqrt (pi * pj) * ((s : ℝ) * VN - EN)) := by ring
  rw [hnum_eq, mul_div_mul_left _ _ (mul_ne_zero hs_ne hsq_ne)]

/-- **General signed Fisher-index formula for the Pearson correlation of two multinomial compound
coordinates** (repairing Eq. (33), Theorem 2, item 5 across all dispersion
regimes). -/
theorem pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hs : 0 < s) (hpi : 0 < (p.weights i : ℝ)) (hpj : 0 < (p.weights j : ℝ))
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P =
      Real.sign ((s : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P - 1) *
        Real.sqrt
          (((fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P - 1) *
              (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P - 1)) /
            (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P *
              fisherIndex (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P)) := by
  rw [pearsonCorr_equalCompoundSum_multinomial_coords hN hY_indep hY_law hNY hij hN_Lp hs hpi hpj
        hEN,
    fisherIndex_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY i hN_Lp hs hpi hEN,
    fisherIndex_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY j hN_Lp hs hpj hEN,
    fisherIndex_def]
  set pi := (p.weights i : ℝ)
  set pj := (p.weights j : ℝ)
  set EN := ∫ ω, (N ω : ℝ) ∂P
  set VN := Var[fun ω ↦ (N ω : ℝ); P]
  set fi := VN / EN
  have hEN_ne : EN ≠ 0 := hEN.ne'
  have hVN_nonneg : 0 ≤ VN := variance_nonneg _ P
  have hfi_nonneg : 0 ≤ fi := div_nonneg hVN_nonneg hEN.le
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1i : 0 ≤ 1 - pi := sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
  have h1j : 0 ≤ 1 - pj := sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one j)
  have hDi_nonneg : 0 ≤ 1 + pi * ((s : ℝ) * fi - 1) := by
    have : 1 + pi * ((s : ℝ) * fi - 1) = (s : ℝ) * pi * fi + (1 - pi) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (mul_nonneg hs_pos.le hpi.le) hfi_nonneg) h1i
  have hDj_nonneg : 0 ≤ 1 + pj * ((s : ℝ) * fi - 1) := by
    have : 1 + pj * ((s : ℝ) * fi - 1) = (s : ℝ) * pj * fi + (1 - pj) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (mul_nonneg hs_pos.le hpj.le) hfi_nonneg) h1j
  have hnum_fi : ((1 + pi * ((s : ℝ) * fi - 1) - 1) * (1 + pj * ((s : ℝ) * fi - 1) - 1)) =
      (pi * pj) * ((s : ℝ) * fi - 1) ^ 2 := by ring
  rw [hnum_fi, Real.sqrt_div (mul_nonneg (mul_nonneg hpi.le hpj.le) (sq_nonneg _)),
    Real.sqrt_mul (mul_nonneg hpi.le hpj.le), Real.sqrt_sq_eq_abs]
  have hnum_scale : (s : ℝ) * VN - EN = EN * ((s : ℝ) * fi - 1) := by
    dsimp [fi]; field_simp [hEN_ne]
  have hden_scale : ((s : ℝ) * pi * VN + EN * (1 - pi)) *
      ((s : ℝ) * pj * VN + EN * (1 - pj)) =
      EN ^ 2 * ((1 + pi * ((s : ℝ) * fi - 1)) * (1 + pj * ((s : ℝ) * fi - 1))) := by
    dsimp [fi]; field_simp [hEN_ne]; ring
  rw [hnum_scale, hden_scale, Real.sqrt_mul (sq_nonneg EN), Real.sqrt_sq hEN.le,
    ← mul_assoc (Real.sqrt (pi * pj)), mul_comm (Real.sqrt (pi * pj)) EN,
    mul_assoc EN, mul_div_mul_left _ _ hEN_ne]
  rcases lt_trichotomy ((s : ℝ) * fi - 1) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
    ring
  · rw [hzero, Real.sign_zero, abs_zero]
    ring
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
    ring

/-- **Unsigned Fisher-index formula for the Pearson correlation when `1 ≤ s * fisherIndex N P`**
(Eq. (33), Theorem 2, item 5): under `1 ≤ s * fisherIndex N P`, the correlation
equals the nonnegative square root
`√(((FI X_{i,N} - 1)(FI X_{j,N} - 1)) / (FI X_{i,N} FI X_{j,N}))`. -/
theorem pearsonCorr_equalCompoundSum_multinomial_coords_eq_fisherIndex_of_one_le [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hs : 0 < s) (hpi : 0 < (p.weights i : ℝ)) (hpj : 0 < (p.weights j : ℝ))
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P)
    (hdisp : 1 ≤ (s : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P =
      Real.sqrt
        (((fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P - 1) *
            (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P - 1)) /
          (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P *
            fisherIndex (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P)) := by
  rw [pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex
    hN hY_indep hY_law hNY hij hN_Lp hs hpi hpj hEN]
  rcases eq_or_lt_of_le hdisp with heq | hlt
  · rw [← heq, sub_self, Real.sign_zero, zero_mul,
      fisherIndex_equalCompoundSum_multinomial_coord hN hY_indep hY_law hNY i hN_Lp hs hpi hEN,
      ← heq]
    simp
  · rw [Real.sign_of_pos (sub_pos.mpr hlt), one_mul]

section SubdispersionCounterexample

private def ceSimplex : StdSimplex ℝ≥0 (Fin 2) :=
  { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
    nonneg := fun _ ↦ by simp
    total := by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      norm_num }

private abbrev ceSummandLaw : Measure (Fin 2 → ℕ) :=
  TauCeti.Probability.multinomialMeasure 1 ceSimplex

private def ceHalfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private abbrev ceCarrier : Type := ℕ × (ℕ → Fin 2 → ℕ)

private def ceProb : Measure ceCarrier :=
  (binomial 2 ceHalfUnit).prod (Measure.infinitePi fun _ : ℕ ↦ ceSummandLaw)

private def ceN : ceCarrier → ℕ := Prod.fst

private def ceY : ℕ → ceCarrier → Fin 2 → ℕ := fun m ω ↦ ω.2 m

/-- **Counterexample to the unsigned Fisher-index correlation formula (Eq. (33))
in the subdispersed regime** (`arXiv:1612.02978v1`, Section 3.1, line 373): for
`N ~ Bin(2, 1/2)`, `s = 1`, and `p = (1/2, 1/2)` on `Fin 2`, we have `s * FI(N) = 1/2 < 1` and
`cor(X_{0,N}, X_{1,N}) = -1/3`, whereas the unsigned square-root formula yields `+1/3 > 0`. -/
theorem correlationCMnFI_subdispersion_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → ℕ) (Y : ℕ → Ω → Fin 2 → ℕ) (p : StdSimplex ℝ≥0 (Fin 2)),
      AEMeasurable N P ∧ iIndepFun Y P ∧
      (∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure 1 p) P) ∧
      IndepFun N (fun ω m ↦ Y m ω) P ∧
      MemLp (fun ω ↦ (N ω : ℝ)) 2 P ∧
      (∀ i, 0 < (p.weights i : ℝ)) ∧
      0 < ∫ ω, (N ω : ℝ) ∂P ∧
      (1 : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P < 1 ∧
      pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P < 0 ∧
      0 < Real.sqrt
        (((fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ)) P - 1) *
            (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P - 1)) /
          (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ)) P *
            fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P)) ∧
      pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P ≠
        Real.sqrt
          (((fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ)) P - 1) *
              (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P - 1)) /
            (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ)) P *
              fisherIndex (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P)) := by
  have : IsProbabilityMeasure ceSummandLaw :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 ceSimplex
  have : IsProbabilityMeasure ceProb := by
    dsimp [ceProb]; infer_instance
  have hN_meas : Measurable ceN := measurable_fst
  have hNY : IndepFun ceN (fun ω m ↦ ceY m ω) ceProb :=
    indepFun_prod measurable_id measurable_id
  have hY_indep : iIndepFun ceY ceProb := by
    have hindep_pi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ceSummandLaw)
      (X := fun _ ↦ (id : (Fin 2 → ℕ) → (Fin 2 → ℕ))) (fun _ ↦ measurable_id)
    have hmp : MeasurePreserving Prod.snd ceProb
        (Measure.infinitePi fun _ : ℕ ↦ ceSummandLaw) :=
      MeasureTheory.measurePreserving_snd
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep_pi ⊢
    intro S sets hsets
    have hinter : (⋂ i ∈ S, ceY i ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun x : ℕ → Fin 2 → ℕ ↦ x i) ⁻¹' sets i) := by
      ext ω; simp [ceY]
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → Fin 2 → ℕ ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
    have hpi_eq := hindep_pi S hsets
    dsimp only [id_eq] at hpi_eq
    rw [hinter, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hpi_eq]
    exact Finset.prod_congr rfl fun i hi ↦
      (hmp.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm
  have hY_law : ∀ m : ℕ, HasLaw (ceY m) ceSummandLaw ceProb := fun m ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ceSummandLaw) m).comp
      (measurePreserving_snd (μ := binomial 2 ceHalfUnit)
        (ν := Measure.infinitePi fun _ : ℕ ↦ ceSummandLaw))).hasLaw
  have hN_law : HasLaw ceN (binomial 2 ceHalfUnit) ceProb :=
    (measurePreserving_fst (μ := binomial 2 ceHalfUnit)
      (ν := Measure.infinitePi fun _ : ℕ ↦ ceSummandLaw)).hasLaw
  have hN_real : HasLaw (fun ω : ceCarrier ↦ (ceN ω : ℝ))
      ((binomial 2 ceHalfUnit).map Nat.cast) ceProb :=
    ⟨(measurable_from_nat.comp hN_meas).aemeasurable,
      by rw [← hN_law.map_eq, Measure.map_map measurable_from_nat hN_meas]; rfl⟩
  have hN_Lp : MemLp (fun ω : ceCarrier ↦ (ceN ω : ℝ)) 2 ceProb := by
    have hbin_Lp : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (binomial 2 ceHalfUnit) := by
      rw [memLp_two_iff_integrable_sq_norm (measurable_from_nat (α := ℝ)).aestronglyMeasurable]
      have hsq : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (binomial 2 ceHalfUnit) :=
        (integrable_map_measure (by fun_prop)
          (measurable_from_nat (α := ℝ)).aemeasurable).mp
          (integrable_map_cast_binomial (n := 2) (p := ceHalfUnit) (f := fun x : ℝ ↦ x ^ 2))
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [← hN_law.map_eq] at hbin_Lp
    exact (memLp_map_measure_iff (measurable_from_nat (α := ℝ)).aestronglyMeasurable
      hN_law.aemeasurable).mp hbin_Lp
  have hEN : ∫ ω : ceCarrier, (ceN ω : ℝ) ∂ceProb = 1 := by
    rw [integral_of_hasLaw_binomial hN_real]
    dsimp [ceHalfUnit]
    norm_num
  have hVN : Var[fun ω : ceCarrier ↦ (ceN ω : ℝ); ceProb] = 1 / 2 := by
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hN_real]
    dsimp [ceHalfUnit]
    norm_num
  have hFI_N : fisherIndex (fun ω : ceCarrier ↦ (ceN ω : ℝ)) ceProb = 1 / 2 := by
    rw [fisherIndex_def, hVN, hEN]
    norm_num
  have hw : ∀ i : Fin 2, (ceSimplex.weights i : ℝ) = 1 / 2 := fun i ↦ by simp [ceSimplex]
  have hFI_X : ∀ i : Fin 2,
      fisherIndex (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω i : ℝ)) ceProb = 3 / 4 :=
    fun i ↦ by
    rw [fisherIndex_equalCompoundSum_multinomial_coord hN_meas.aemeasurable hY_indep hY_law hNY i
      hN_Lp (by norm_num) (by rw [hw]; norm_num) (by rw [hEN]; norm_num),
      hw i, hFI_N]
    norm_num
  have hcorr : pearsonCorr (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 0 : ℝ))
      (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 1 : ℝ)) ceProb = -1 / 3 := by
    rw [pearsonCorr_equalCompoundSum_multinomial_coords_eq_sign_fisherIndex
      hN_meas.aemeasurable hY_indep hY_law hNY (by decide : (0 : Fin 2) ≠ 1) hN_Lp
      (by norm_num) (by rw [hw]; norm_num) (by rw [hw]; norm_num) (by rw [hEN]; norm_num),
      hFI_N, hFI_X 0, hFI_X 1]
    have hneg : ((1 : ℕ) : ℝ) * (1 / 2) - 1 < 0 := by norm_num
    rw [Real.sign_of_neg hneg]
    have hrad : (((3 / 4 : ℝ) - 1) * ((3 / 4 : ℝ) - 1)) / ((3 / 4 : ℝ) * (3 / 4 : ℝ)) =
        (1 / 3 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt
      (((fisherIndex (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 0 : ℝ)) ceProb - 1) *
          (fisherIndex (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 1 : ℝ)) ceProb - 1)) /
        (fisherIndex (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 0 : ℝ)) ceProb *
          fisherIndex (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 1 : ℝ)) ceProb)) := by
    rw [hFI_X 0, hFI_X 1]
    have hrad : (((3 / 4 : ℝ) - 1) * ((3 / 4 : ℝ) - 1)) / ((3 / 4 : ℝ) * (3 / 4 : ℝ)) =
        (1 / 3 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨ceCarrier, inferInstance, ceProb, inferInstance, ceN, ceY, ceSimplex,
    hN_meas.aemeasurable, hY_indep, hY_law, hNY, hN_Lp,
    fun i ↦ by rw [hw]; norm_num, by rw [hEN]; norm_num,
    by rw [hFI_N]; norm_num, by rw [hcorr]; norm_num, hsqrt_pos, by linarith⟩

end SubdispersionCounterexample

end PairwiseCorrelation

/-! ### 4. Comparative Statics of Multinomial Compound Dispersion (Section 4) -/

section ComparativeStatics

/-- **Strict increase of `fisherIndex X_{i,N}` in `fisherIndex N`** (Section 4, lines 701–702):
for fixed `s > 0` and `p_i > 0`, increasing `fisherIndex N` strictly increases
`fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_multinomial_coord_lt_of_count_lt
    {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [Fintype ι] {N₁ : Ω₁ → ℕ} {Y₁ : ℕ → Ω₁ → ι → ℕ} {N₂ : Ω₂ → ℕ} {Y₂ : ℕ → Ω₂ → ι → ℕ}
    {s : ℕ} {p : StdSimplex ℝ≥0 ι} {i : ι}
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_law : ∀ m, HasLaw (Y₁ m) (TauCeti.Probability.multinomialMeasure s p) P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_law : ∀ m, HasLaw (Y₂ m) (TauCeti.Probability.multinomialMeasure s p) P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂)
    (hs : 0 < s) (hpi : 0 < (p.weights i : ℝ))
    (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁) (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂)
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i : ℝ)) P₂ := by
  rw [fisherIndex_equalCompoundSum_multinomial_coord hN₁ hY₁_indep hY₁_law hNY₁ i hN₁_Lp hs hpi
        hEN₁,
    fisherIndex_equalCompoundSum_multinomial_coord hN₂ hY₂_indep hY₂_law hNY₂ i hN₂_Lp hs hpi
      hEN₂]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hprod : 0 < (p.weights i : ℝ) * (s : ℝ) := mul_pos hpi hs_pos
  nlinarith

/-- **Strict increase of `fisherIndex X_{i,N}` in the multinomial trial count `s`**
(Section 4, lines 701–702): for fixed `p_i > 0` and `fisherIndex N > 0`, increasing `s`
(`s₁ < s₂`) strictly increases `fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_multinomial_coord_lt_of_trials_lt
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {N : Ω → ℕ} {Y₁ Y₂ : ℕ → Ω → ι → ℕ} {s₁ s₂ : ℕ} {p : StdSimplex ℝ≥0 ι} {i : ι}
    (hN : AEMeasurable N P) (hY₁_indep : iIndepFun Y₁ P)
    (hY₁_law : ∀ m, HasLaw (Y₁ m) (TauCeti.Probability.multinomialMeasure s₁ p) P)
    (hNY₁ : IndepFun N (fun ω m ↦ Y₁ m ω) P)
    (hY₂_indep : iIndepFun Y₂ P)
    (hY₂_law : ∀ m, HasLaw (Y₂ m) (TauCeti.Probability.multinomialMeasure s₂ p) P)
    (hNY₂ : IndepFun N (fun ω m ↦ Y₂ m ω) P)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hpi : 0 < (p.weights i : ℝ)) (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P)
    (hFI_N : 0 < fisherIndex (fun ω ↦ (N ω : ℝ)) P) (hs : s₁ < s₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N Y₁ ω i : ℝ)) P <
      fisherIndex (fun ω ↦ (equalCompoundSum N Y₂ ω i : ℝ)) P := by
  have hs₂_pos : 0 < s₂ := Nat.zero_lt_of_lt hs
  rw [fisherIndex_equalCompoundSum_multinomial_coord hN hY₂_indep hY₂_law hNY₂ i hN_Lp hs₂_pos hpi
    hEN]
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁_pos
  · have hae_zero : (fun ω ↦ (equalCompoundSum N Y₁ ω i : ℝ)) =ᵐ[P] 0 := by
      have h_each : ∀ m : ℕ, ∀ᵐ ω ∂P, Y₁ m ω i = 0 := fun m ↦ by
        have : IsProbabilityMeasure (P.map (Y₁ m)) :=
          (Measure.isProbabilityMeasure_map_iff (hY₁_law m).aemeasurable).mpr inferInstance
        have hset0 : ({(0 : ι → ℕ)} : Set (ι → ℕ)) = {v : ι → ℕ | ∑ r : ι, v r = 0} := by
          ext v; simp [Finset.sum_eq_zero_iff, funext_iff]
        have hprob : (P.map (Y₁ m)) {(0 : ι → ℕ)} = 1 := by
          rw [hset0, (hY₁_law m).map_eq]
          exact TauCeti.Probability.multinomialMeasure_sum_eq 0 p
        have hcompl0 : (P.map (Y₁ m)) ({(0 : ι → ℕ)}ᶜ) = 0 :=
          (prob_compl_eq_zero_iff (measurableSet_singleton _)).mpr hprob
        rw [Measure.map_apply_of_aemeasurable (hY₁_law m).aemeasurable
          (measurableSet_singleton _).compl] at hcompl0
        filter_upwards [ae_iff.mpr hcompl0] with ω hω
        exact congr_fun hω i
      filter_upwards [ae_all_iff.mpr h_each] with ω hω
      simp [equalCompoundSum_apply, hω]
    rw [fisherIndex_congr hae_zero, fisherIndex_zero]
    have h1i : 0 ≤ 1 - (p.weights i : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast p.weights_apply_le_one i)
    have hs₂_real : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂_pos
    have : 1 + (p.weights i : ℝ) * ((s₂ : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P - 1) =
        (1 - (p.weights i : ℝ)) +
          (p.weights i : ℝ) * (s₂ : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P := by
      ring
    rw [this]
    exact add_pos_of_nonneg_of_pos h1i (mul_pos (mul_pos hpi hs₂_real) hFI_N)
  · rw [fisherIndex_equalCompoundSum_multinomial_coord hN hY₁_indep hY₁_law hNY₁ i hN_Lp
      hs₁_pos hpi hEN]
    have hs_lt : (s₁ : ℝ) < (s₂ : ℝ) := Nat.cast_lt.mpr hs
    have hprod : 0 < (p.weights i : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P := mul_pos hpi hFI_N
    nlinarith

end ComparativeStatics

end Papers.arxiv_1612_02978

end

end
