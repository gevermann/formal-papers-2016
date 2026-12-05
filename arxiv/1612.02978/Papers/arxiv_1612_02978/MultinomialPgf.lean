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

public import Papers.arxiv_1612_02978.GeneralPgf
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Multinomial.Aggregation

/-!
# Generating Functions and Probability Mass Functions of Multinomial Compound Sums

This module specializes the general compound random-sum theory of `arXiv:1612.02978v1` (Section 3.1,
Theorem 2 items 1, 2, 3, 7, 8 and Note 3) to independent multinomial summands
$Y_m \sim \mathrm{Mn}(s; p_1, \dots, p_k)$:

1. **Joint PGF and joint PMF** (Theorem 2, item 1 and Eq. (23)): composition
   $G_{X_N}(z) = G_{sN}(\sum_i p_i z_i)$, zero atom $P(X_N = 0) = P(N = 0)$ for $s > 0$,
   multinomial-weighted joint point masses on multiples of $s$, and vanishing off multiples of $s$.
2. **Subset marginals and augmented compound law** (Eq. (24), Eq. (25)):
   subvector PGFs, the augmented simplex `augSimplex`, law identification of
   $(X_{e(m), N}, N s - \sum_m X_{e(m), N})$ as
   $C\,N\,\mathrm{Mn}(s; p_{e(\cdot)}, 1 - \sum_m p_{e(m)})$,
   and the series expansion of subset marginal point masses.
3. **Coordinate sum, binomial conditional law, and Note 3**: PGF and PMF of $\sum_i X_{i,N}$, the
   binomial conditional law $(X_{i,N} \mid \sum_r X_{r,N} = j) \sim \mathrm{Bi}(j; p_i)$, and the
   antidiagonal identity $\sum_{j_1 + \dots + j_n = m} \prod_r \binom{s}{j_r} = \binom{ns}{m}$.

## Main declarations

* `convolutionPower_multinomialMeasure`: additive convolution power of `multinomialMeasure`.
* `vecPgf_equalCompoundSum_multinomial`: joint PGF formula (Theorem 2, item 1).
* `prob_equalCompoundSum_multinomial_eq_zero`,
  `prob_equalCompoundSum_multinomial_of_dvd`,
  `prob_equalCompoundSum_multinomial_eq_zero_of_not_dvd`: zero atom & joint PMF (Eq. (23)).
* `augSimplex`, `vecPgf_equalCompoundSum_multinomial_subvector`,
  `hasLaw_equalCompoundSum_multinomial_subvector_aug`,
  `prob_equalCompoundSum_multinomial_subvector`: subset PGF, augmented compound law, and subset
  PMF (Eq. (24), Eq. (25)).
* `pgf_sum_equalCompoundSum_multinomial`, `prob_sum_equalCompoundSum_multinomial`: total-sum PGF
  and PMF (Theorem 2, item 7).
* `map_cond_equalCompoundSum_multinomial_given_sum`: binomial conditional law given the total
  coordinate sum (Theorem 2, item 8).
* `sum_piAntidiag_prod_choose_eq_choose_mul`: antidiagonal Vandermonde-type binomial identity
  (Note 3).

## Source correspondence

* `Pliska2016.tex`, Section 3.1, Theorem 2, item 1 (line 300):
  `vecPgf_equalCompoundSum_multinomial`.
* `Pliska2016.tex`, Section 3.1, Theorem 2, item 2 (Eq. (23), lines 301–311):
  `prob_equalCompoundSum_multinomial_eq_zero`, `prob_equalCompoundSum_multinomial_of_dvd`,
  `prob_equalCompoundSum_multinomial_eq_zero_of_not_dvd`.
* `Pliska2016.tex`, Section 3.1, Theorem 2, item 3 (Eq. (24),
  Eq. (25), lines 312–330): `augSimplex`,
  `vecPgf_equalCompoundSum_multinomial_subvector`,
  `hasLaw_equalCompoundSum_multinomial_subvector_aug`,
  `prob_equalCompoundSum_multinomial_subvector`.
* `Pliska2016.tex`, Section 3.1, Theorem 2, item 7 (lines 378–380):
  `pgf_sum_equalCompoundSum_multinomial`, `prob_sum_equalCompoundSum_multinomial`.
* `Pliska2016.tex`, Section 3.1, Theorem 2, item 8 (line 381):
  `map_cond_equalCompoundSum_multinomial_given_sum`.
* `Pliska2016.tex`, Section 3.1, Note 3 (lines 484–504):
  `sum_piAntidiag_prod_choose_eq_choose_mul`.

## Formalization notes

The binomial conditional statement (Item 8) holds for all $j \ge 1$ with
positive conditioning probability (in fact for all $j \in \mathbb{N}$).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1612_02978

/-! ### 1. Multinomial Convolution Powers and Private Helpers -/

section ConvolutionPower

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

private lemma pgf_zero_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} (hN : AEMeasurable N P) :
    TauCeti.Probability.pgf N P 0 = P.real {ω | N ω = 0} := by
  have hnull : NullMeasurableSet {ω | N ω = 0} P :=
    hN.nullMeasurable (measurableSet_singleton 0)
  have heq : (fun ω ↦ (0 : ℝ) ^ N ω) = Set.indicator {ω | N ω = 0} 1 := by
    ext ω
    by_cases hω : N ω = 0 <;> simp [hω, zero_pow]
  rw [TauCeti.Probability.pgf_def, heq, integral_indicator₀ hnull]
  simp

private lemma nonempty_of_stdSimplex {ι : Type*} [Finite ι] (p : StdSimplex ℝ≥0 ι) :
    Nonempty ι := by
  cases nonempty_fintype ι
  by_contra hempty
  have : IsEmpty ι := not_nonempty_iff.mp hempty
  have htot := p.total_of_fintype
  simp at htot

private lemma map_convolutionPower_addMonoidHom {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [AddCommMonoid α] [AddCommMonoid β] [MeasurableAdd₂ α]
    [MeasurableAdd₂ β] (μ : Measure α) [IsProbabilityMeasure μ] (φ : α →+ β)
    (hφ : Measurable φ) (n : ℕ) :
    (μ.convolutionPower n).map φ = (μ.map φ).convolutionPower n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero,
      Measure.map_dirac 0, map_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ,
      Measure.map_conv_addMonoidHom φ hφ, ih]

private lemma charFun_convolutionPower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (t : E) :
    charFun (μ.convolutionPower n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero, charFun_dirac]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, charFun_conv]
    simp only [ih, pow_succ]

/-- The `n`-fold additive convolution power of `TauCeti.Probability.multinomialMeasure s p` is
`TauCeti.Probability.multinomialMeasure (n * s) p`. -/
theorem convolutionPower_multinomialMeasure {ι : Type*} [Fintype ι] (s n : ℕ)
    (p : StdSimplex ℝ≥0 ι) :
    (TauCeti.Probability.multinomialMeasure s p).convolutionPower n =
      TauCeti.Probability.multinomialMeasure (n * s) p := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure s p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s p
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure (n * s) p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure (n * s) p
  apply (TauCeti.Probability.measurableEmbedding_multinomialToEuclidean (ι := ι)).map_injective
  let toEucHom : (ι → ℕ) →+ EuclideanSpace ℝ ι :=
    { toFun := TauCeti.Probability.multinomialToEuclidean
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  change ((TauCeti.Probability.multinomialMeasure s p).convolutionPower n).map toEucHom =
    (TauCeti.Probability.multinomialMeasure (n * s) p).map
      TauCeti.Probability.multinomialToEuclidean
  rw [map_convolutionPower_addMonoidHom _ toEucHom
    TauCeti.Probability.measurable_multinomialToEuclidean n]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_convolutionPower]
  change charFun ((TauCeti.Probability.multinomialMeasure s p).map
      TauCeti.Probability.multinomialToEuclidean) t ^ n =
    charFun ((TauCeti.Probability.multinomialMeasure (n * s) p).map
      TauCeti.Probability.multinomialToEuclidean) t
  rw [TauCeti.Probability.charFun_map_multinomialToEuclidean_multinomialMeasure,
    TauCeti.Probability.charFun_map_multinomialToEuclidean_multinomialMeasure,
    ← pow_mul, mul_comm s n]

private lemma compoundMeasure_multinomial_real_singleton {ι : Type*} [Fintype ι]
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (s : ℕ) (p : StdSimplex ℝ≥0 ι) (y : ι → ℕ) :
    (compoundMeasure ρ (TauCeti.Probability.multinomialMeasure s p)).real {y} =
      TauCeti.Probability.multinomialWeightReal p.weights y *
        ρ.real {n : ℕ | ∑ i, y i = n * s} := by
  let ν := TauCeti.Probability.multinomialMeasure s p
  have : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s p
  rw [compoundMeasure_def,
    Measure.bind_apply_real Measurable.of_discrete.aemeasurable (measurableSet_singleton y)
      (Eventually.of_forall fun n ↦ measure_ne_top (ν.convolutionPower n) {y})]
  have hint : Integrable (fun n : ℕ ↦ (ν.convolutionPower n).real {y}) ρ :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_countable hint]
  have hterm : ∀ n : ℕ,
      ρ.real {n} • (ν.convolutionPower n).real {y} =
        TauCeti.Probability.multinomialWeightReal p.weights y *
          ({n : ℕ | ∑ i, y i = n * s}.indicator (fun k ↦ ρ.real {k}) n) := fun n ↦ by
    rw [smul_eq_mul, convolutionPower_multinomialMeasure,
      show (TauCeti.Probability.multinomialMeasure (n * s) p).real {y} =
        (TauCeti.Probability.multinomialMeasure (n * s) p {y}).toReal from rfl,
      TauCeti.Probability.multinomialMeasure_singleton]
    by_cases hn : ∑ i, y i = n * s
    · rw [ite_eq_left hn, TauCeti.Probability.multinomialWeight_toReal,
        Set.indicator_of_mem (by simpa using hn), mul_comm]
    · rw [ite_eq_right hn, ENNReal.toReal_zero, mul_zero,
        Set.indicator_of_notMem (by simpa using hn), mul_zero]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hmeas : MeasurableSet {n : ℕ | ∑ i, y i = n * s} := MeasurableSet.of_discrete
  have hint_ind : Integrable ({n : ℕ | ∑ i, y i = n * s}.indicator (1 : ℕ → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator hmeas
  rw [← integral_indicator_one hmeas, integral_countable hint_ind]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ {n : ℕ | ∑ i, y i = n * s} <;> simp [hn]

private lemma ae_sum_summand_eq_trials {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {Y : ℕ → Ω → ι → ℕ} {s : ℕ}
    {p : StdSimplex ℝ≥0 ι}
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, ∑ i : ι, Y m ω i = s := by
  refine ae_all_iff.mpr fun m ↦ ?_
  have hmeas : MeasurableSet {v : ι → ℕ | ∑ i : ι, v i = s} := MeasurableSet.of_discrete
  have : IsProbabilityMeasure (P.map (Y m)) :=
    (Measure.isProbabilityMeasure_map_iff (hY_law m).aemeasurable).mpr inferInstance
  have hprob : (P.map (Y m)) {v : ι → ℕ | ∑ i : ι, v i = s} = 1 := by
    rw [(hY_law m).map_eq]
    exact TauCeti.Probability.multinomialMeasure_sum_eq s p
  have hcompl0 : (P.map (Y m)) ({v : ι → ℕ | ∑ i : ι, v i = s}ᶜ) = 0 :=
    (prob_compl_eq_zero_iff hmeas).mpr hprob
  rw [Measure.map_apply_of_aemeasurable (hY_law m).aemeasurable hmeas.compl] at hcompl0
  rw [ae_iff]
  exact hcompl0

private lemma sum_equalCompoundSum_multinomial_ae {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {N : Ω → ℕ}
    {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P) :
    (fun ω ↦ ∑ i : ι, equalCompoundSum N Y ω i) =ᵐ[P] fun ω ↦ s * N ω := by
  filter_upwards [ae_sum_summand_eq_trials hY_law] with ω hω
  simp_rw [equalCompoundSum_apply]
  rw [Finset.sum_comm]
  simp [hω, mul_comm]

end ConvolutionPower

/-! ### 2. Joint PGF and Joint PMF of Multinomial Compound Sums (Theorem 2, Items 1–2) -/

section JointDistribution

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}

/-- **Joint PGF of a multinomial compound random sum** (Theorem 2, item 1, line 300):
for `Y_m ~ Mn(s; p)` i.i.d. and independent of `N`,
`vecPgf (equalCompoundSum N Y) P z = pgf (s * N) P (∑ i, p_i * z_i)` on `[-1, 1]^ι`. -/
theorem vecPgf_equalCompoundSum_multinomial [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf (equalCompoundSum N Y) P z =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (∑ i, (p.weights i : ℝ) * z i) := by
  rw [vecPgf_equalCompoundSum hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hz,
    HasLaw.vecPgf_eq (hY_law 0) z, vecPgf_multinomialMeasure, pgf_mul_const_left]

/-- **Zero atom of a multinomial compound random sum** (Theorem 2, item 2): for `0 < s`,
`P(X_N = 0) = P(N = 0)`. -/
theorem prob_equalCompoundSum_multinomial_eq_zero [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (hs : 0 < s) :
    P.real {ω | equalCompoundSum N Y ω = 0} = P.real {ω | N ω = 0} := by
  have : Nonempty ι := nonempty_of_stdSimplex p
  rw [prob_equalCompoundSum_eq_zero hN hY_indep (identDistrib_of_hasLaw hY_law) hNY,
    measureReal_eq_map_singleton (hY_law 0).aemeasurable 0, (hY_law 0).map_eq,
    TauCeti.Probability.multinomialMeasure_real_singleton]
  simp only [Pi.zero_apply, Finset.sum_const_zero, ite_eq_right (Ne.symm hs.ne'),
    pgf_zero_eq_measureReal hN]

/-- **Joint PMF of a multinomial compound random sum** (Eq. (23), Theorem 2, item 2):
for every `s : ℕ` and `x : ι → ℕ` (in particular whenever `∑ i, x i` is a multiple of `s`),
`P(X_N = x) = multinomialWeightReal p.weights x * P(N * s = ∑ i, x i)`. -/
theorem prob_equalCompoundSum_multinomial_of_dvd [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (x : ι → ℕ) :
    P.real {ω | equalCompoundSum N Y ω = x} =
      TauCeti.Probability.multinomialWeightReal p.weights x *
        P.real {ω | N ω * s = ∑ i, x i} := by
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have hlaw := hasLaw_equalCompoundSum_of_hasLaw hY_indep hY_law ⟨hN, rfl⟩ hNY
  rw [measureReal_eq_map_singleton hlaw.aemeasurable x, hlaw.map_eq,
    compoundMeasure_multinomial_real_singleton]
  congr 1
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hN MeasurableSet.of_discrete]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_comm (N ω) s]
  exact eq_comm

/-- **Vanishing of the joint PMF of a multinomial compound random sum off multiples of `s`**
(Theorem 2, item 2): when `∑ i, x i` is not a multiple of `s`, `P(X_N = x) = 0`. -/
theorem prob_equalCompoundSum_multinomial_eq_zero_of_not_dvd [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {x : ι → ℕ}
    (hx : ¬ ∃ n : ℕ, ∑ i, x i = n * s) :
    P.real {ω | equalCompoundSum N Y ω = x} = 0 := by
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have hlaw := hasLaw_equalCompoundSum_of_hasLaw hY_indep hY_law ⟨hN, rfl⟩ hNY
  rw [measureReal_eq_map_singleton hlaw.aemeasurable x, hlaw.map_eq,
    compoundMeasure_multinomial_real_singleton]
  have hempty : {n : ℕ | ∑ i, x i = n * s} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ hx ⟨n, h⟩
  simp [hempty]

end JointDistribution

/-! ### 3. Subset Marginals and Augmented Compound Law (Theorem 2, Item 3) -/

section Subvectors

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}

/-- **Subvector PGF of a multinomial compound random sum** (Eq. (24),
Theorem 2, item 3): along `e : κ ↪ ι` and for `∀ m, |z m| ≤ 1`,
`vecPgf (fun ω m ↦ equalCompoundSum N Y ω (e m)) P z` equals
`pgf (s * N) P ((∑ m, p_{e m} * z m) + (1 - ∑ m, p_{e m}))`. -/
theorem vecPgf_equalCompoundSum_multinomial_subvector [Fintype κ] [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (e : κ ↪ ι) {z : κ → ℝ} (hz : ∀ m, |z m| ≤ 1) :
    vecPgf (fun ω m ↦ equalCompoundSum N Y ω (e m)) P z =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P
        ((∑ m, (p.weights (e m) : ℝ) * z m) + (1 - ∑ m, (p.weights (e m) : ℝ))) := by
  classical
  rw [vecPgf_equalCompoundSum_subvector hN hY_indep (identDistrib_of_hasLaw hY_law) hNY e hz,
    HasLaw.vecPgf_eq (hY_law 0) (embedOnes e z), vecPgf_multinomialMeasure, pgf_mul_const_left]
  congr 2
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e)), add_comm]
  congr 1
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [embedOnes_apply_emb]
  · have hrest : ∑ j ∈ Finset.univ \ Finset.univ.map e, (p.weights j : ℝ) * embedOnes e z j =
        ∑ j ∈ Finset.univ \ Finset.univ.map e, (p.weights j : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ Set.range e := fun ⟨m, hm⟩ ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_map.mpr ⟨m, Finset.mem_univ m, hm⟩)
      rw [embedOnes_apply_of_notMem e z hj_not, mul_one]
    have htot : (∑ j ∈ Finset.univ \ Finset.univ.map e, (p.weights j : ℝ)) +
        ∑ j ∈ Finset.univ.map e, (p.weights j : ℝ) = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e))]
      exact_mod_cast p.total_of_fintype
    rw [Finset.sum_map] at htot
    linarith

/-- The augmented probability simplex on `Option κ` placing `p.weights (e m)` on `some m` and the
complementary weight `∑ i ∈ Finset.univ \ Finset.univ.map e, p.weights i` on `none`. -/
def augSimplex [Fintype κ] [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ≥0 ι) (e : κ ↪ ι) :
    StdSimplex ℝ≥0 (Option κ) :=
  { weights := Finsupp.equivFunOnFinite.symm fun o : Option κ ↦
      match o with
      | some m => p.weights (e m)
      | none => ∑ i ∈ Finset.univ \ Finset.univ.map e, p.weights i
    nonneg := fun o ↦ by cases o <;> simp [Finsupp.equivFunOnFinite]
    total := by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_option]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [← Finset.sum_map Finset.univ e p.weights,
        Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e))]
      exact p.total_of_fintype }

@[simp]
theorem augSimplex_weights_some [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (e : κ ↪ ι) (m : κ) :
    (augSimplex p e).weights (some m) = p.weights (e m) := by
  simp [augSimplex]

@[simp]
theorem augSimplex_weights_none [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (e : κ ↪ ι) :
    (augSimplex p e).weights none = ∑ i ∈ Finset.univ \ Finset.univ.map e, p.weights i := by
  simp [augSimplex]

theorem augSimplex_weights_none_coe [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (e : κ ↪ ι) :
    ((augSimplex p e).weights none : ℝ) = 1 - ∑ m : κ, (p.weights (e m) : ℝ) := by
  rw [augSimplex_weights_none, NNReal.coe_sum]
  have htot : (∑ i ∈ Finset.univ \ Finset.univ.map e, (p.weights i : ℝ)) +
      ∑ i ∈ Finset.univ.map e, (p.weights i : ℝ) = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e))]
    exact_mod_cast p.total_of_fintype
  rw [Finset.sum_map] at htot
  linarith

private def augCellMap [Fintype κ] (e : κ ↪ ι) (i : ι) : Option κ := by
  classical
  exact if h : ∃ m : κ, e m = i then some (Classical.choose h) else none

private theorem augCellMap_def [Fintype κ] (e : κ ↪ ι) (i : ι) :
    augCellMap e i =
      @dite (Option κ) (∃ m : κ, e m = i) (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by
  dsimp [augCellMap]
  congr

private lemma augCellMap_apply_emb [Fintype κ] (e : κ ↪ ι) (m : κ) :
    augCellMap e (e m) = some m := by
  classical
  rw [augCellMap_def]
  have hex : ∃ m' : κ, e m' = e m := ⟨m, rfl⟩
  have hdec : @dite (Option κ) (∃ m' : κ, e m' = e m) (Classical.propDecidable _)
      (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) =
      some (Classical.choose hex) := dite_eq_left hex
  rw [hdec]
  exact congrArg some (e.injective (Classical.choose_spec hex))

private lemma augCellMap_apply_of_notMem [Fintype κ] (e : κ ↪ ι) {i : ι} (hi : i ∉ Set.range e) :
    augCellMap e i = none := by
  classical
  rw [augCellMap_def]
  exact dite_eq_right (by simpa [Set.mem_range] using hi)

private lemma simplex_map_augCellMap [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) (e : κ ↪ ι) :
    p.map (augCellMap e) = augSimplex p e := by
  classical
  ext o
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  cases o with
  | none =>
    rw [augSimplex_weights_none]
    congr 1
    rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e))]
    have hzero : ∑ i ∈ Finset.univ.map e,
        (Finsupp.single (augCellMap e i) (p.weights i)) none = 0 := by
      rw [Finset.sum_map]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [augCellMap_apply_emb]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnot : i ∉ Set.range e := by
      rintro ⟨m, rfl⟩
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map.mpr ⟨m, Finset.mem_univ m, rfl⟩)
    simp [augCellMap_apply_of_notMem e hnot]
  | some m =>
    rw [augSimplex_weights_some, Finset.sum_eq_single (e m)]
    · simp [augCellMap_apply_emb]
    · intro i _ hne
      have hne' : augCellMap e i ≠ some m := by
        by_cases hi : i ∈ Set.range e
        · rcases hi with ⟨m', rfl⟩
          rw [augCellMap_apply_emb]
          exact fun h ↦ hne (congrArg e (Option.some.inj h))
        · rw [augCellMap_apply_of_notMem e hi]
          exact fun h ↦ by cases h
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ (e m)) h

private lemma funOnFinite_map_augCellMap_some [Fintype κ] [Finite ι] (e : κ ↪ ι)
    (v : ι → ℕ) (m : κ) :
    FunOnFinite.map (M := ℕ) (augCellMap e) v (some m) = v (e m) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [FunOnFinite.map_apply_apply, Finset.sum_eq_single_of_mem (e m)]
  · simp [Finset.mem_filter, augCellMap_apply_emb]
  · intro i hmem hne
    have hne' : augCellMap e i ≠ some m := by
      by_cases hi : i ∈ Set.range e
      · rcases hi with ⟨m', rfl⟩
        rw [augCellMap_apply_emb]
        exact fun h ↦ hne (congrArg e (Option.some.inj h))
      · rw [augCellMap_apply_of_notMem e hi]
        exact fun h ↦ by cases h
    exact absurd (Finset.mem_filter.mp hmem).2 hne'

private lemma funOnFinite_map_augCellMap_none [Fintype κ] [Fintype ι] [DecidableEq ι]
    (e : κ ↪ ι) (v : ι → ℕ) :
    FunOnFinite.map (M := ℕ) (augCellMap e) v none =
      ∑ i ∈ Finset.univ \ Finset.univ.map e, v i := by
  classical
  rw [FunOnFinite.map_apply_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_map]
  constructor
  · intro h hmem
    rcases hmem with ⟨m, _, rfl⟩
    rw [augCellMap_apply_emb] at h
    cases h
  · intro h
    exact augCellMap_apply_of_notMem e h

/-- **Augmented compound law for a subvector and its residual** (Theorem 2, item 3):
the `Option κ`-valued random vector sending `some m ↦ equalCompoundSum N Y ω (e m)` and
`none ↦ N ω * s - ∑ m, equalCompoundSum N Y ω (e m)` has law
`compoundMeasure (P.map N) (TauCeti.Probability.multinomialMeasure s (augSimplex p e))`. -/
theorem hasLaw_equalCompoundSum_multinomial_subvector_aug [Fintype κ] [Fintype ι] [DecidableEq ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (e : κ ↪ ι) :
    HasLaw
      (fun ω (o : Option κ) ↦
        match o with
        | some m => equalCompoundSum N Y ω (e m)
        | none => N ω * s - ∑ m, equalCompoundSum N Y ω (e m))
      (compoundMeasure (P.map N)
        (TauCeti.Probability.multinomialMeasure s (augSimplex p e))) P := by
  classical
  let φ : (ι → ℕ) → (Option κ → ℕ) := FunOnFinite.map (M := ℕ) (augCellMap e)
  have hφ : Measurable φ := Measurable.of_discrete
  let Z : ℕ → Ω → Option κ → ℕ := fun r ω ↦ φ (Y r ω)
  have hZ_indep : iIndepFun Z P := hY_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hZ_law : ∀ r,
      HasLaw (Z r) (TauCeti.Probability.multinomialMeasure s (augSimplex p e)) P := fun r ↦ by
    have hcomp := (⟨hφ.aemeasurable, rfl⟩ :
      HasLaw φ ((TauCeti.Probability.multinomialMeasure s p).map φ)
        (TauCeti.Probability.multinomialMeasure s p)).comp (hY_law r)
    rw [TauCeti.Probability.map_funOnFinite_map_multinomialMeasure,
      simplex_map_augCellMap] at hcomp
    exact hcomp
  have hφ_seq : Measurable (fun seq : ℕ → ι → ℕ ↦ fun r : ℕ ↦ φ (seq r)) :=
    measurable_pi_iff.mpr fun r ↦ hφ.comp (measurable_pi_apply r)
  have hNZ : IndepFun N (fun ω r ↦ Z r ω) P := hNY.comp measurable_id hφ_seq
  have hlaw_Z := hasLaw_equalCompoundSum_of_hasLaw hZ_indep hZ_law ⟨hN, rfl⟩ hNZ
  refine hlaw_Z.congr ?_
  filter_upwards [ae_sum_summand_eq_trials hY_law] with ω hω
  ext o
  cases o with
  | some m =>
    simp [Z, φ, equalCompoundSum_apply, funOnFinite_map_augCellMap_some]
  | none =>
    simp only [Z, φ, equalCompoundSum_apply, funOnFinite_map_augCellMap_none]
    have hsplit : ∀ r : ℕ, (∑ i ∈ Finset.univ \ Finset.univ.map e, Y r ω i) +
        ∑ m : κ, Y r ω (e m) = s := fun r ↦ by
      rw [← Finset.sum_map Finset.univ e (fun i ↦ Y r ω i),
        Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map e))]
      exact hω r
    have hsum_eq : (∑ r ∈ Finset.range (N ω), ∑ i ∈ Finset.univ \ Finset.univ.map e, Y r ω i) +
        ∑ m : κ, ∑ r ∈ Finset.range (N ω), Y r ω (e m) = N ω * s := by
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      simp_rw [hsplit]
      simp [mul_comm]
    exact (eq_tsub_of_add_eq hsum_eq).symm

/-- **Subset marginal PMF of a multinomial compound random sum** (Eq. (25),
Theorem 2, item 3): along `e : κ ↪ ι`,
`P(∀ m, X_{e(m), N} = x_m)` equals
`((∏ m, p_{e(m)}^{x_m}) / (∏ m, x_m!)) * ∑' m, ((m + ∑ r, x_r)! / m!) * (1 - ∑ r, p_{e(r)})^m *
P(s * N = m + ∑ r, x_r)`. -/
theorem prob_equalCompoundSum_multinomial_subvector [Fintype κ] [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (e : κ ↪ ι) (x : κ → ℕ) :
    P.real {ω | ∀ m, equalCompoundSum N Y ω (e m) = x m} =
      ((∏ m, (p.weights (e m) : ℝ) ^ x m) / (∏ m, ((x m).factorial : ℝ))) *
        ∑' m : ℕ, (((m + ∑ r, x r).factorial : ℝ) / (m.factorial : ℝ)) *
          (1 - ∑ r, (p.weights (e r) : ℝ)) ^ m *
          P.real {ω | s * N ω = m + ∑ r, x r} := by
  classical
  let X_aug : Ω → Option κ → ℕ := fun ω o ↦
    match o with
    | some m => equalCompoundSum N Y ω (e m)
    | none => N ω * s - ∑ m, equalCompoundSum N Y ω (e m)
  have hlaw_aug : HasLaw X_aug
      (compoundMeasure (P.map N) (TauCeti.Probability.multinomialMeasure s (augSimplex p e))) P :=
    hasLaw_equalCompoundSum_multinomial_subvector_aug hN hY_indep hY_law hNY e
  let μ_aug := compoundMeasure (P.map N)
    (TauCeti.Probability.multinomialMeasure s (augSimplex p e))
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure s (augSimplex p e)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s (augSimplex p e)
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have hset_eq : {ω | ∀ m, equalCompoundSum N Y ω (e m) = x m} =
      X_aug ⁻¹' {y : Option κ → ℕ | ∀ m, y (some m) = x m} := by
    ext ω; simp [X_aug]
  have h_union : {y : Option κ → ℕ | ∀ m, y (some m) = x m} =
      ⋃ m : ℕ, {fun o : Option κ ↦ o.elim m x} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hy
      refine ⟨y none, ?_⟩
      ext o
      cases o <;> simp [hy]
    · rintro ⟨m, rfl⟩ r
      rfl
  have hdisj : Pairwise
      (Function.onFun Disjoint fun m : ℕ ↦
        ({fun o : Option κ ↦ o.elim m x} : Set (Option κ → ℕ))) := by
    intro m₁ m₂ hne
    rw [Function.onFun, disjoint_singleton]
    intro h
    exact hne (congr_fun h none)
  have h_meas_iUnion : μ_aug (⋃ m : ℕ, {fun o : Option κ ↦ o.elim m x}) =
      ∑' m : ℕ, μ_aug {fun o : Option κ ↦ o.elim m x} :=
    measure_iUnion hdisj fun _ ↦ measurableSet_singleton _
  have hsumm_lhs : Summable fun m : ℕ ↦ μ_aug.real {fun o : Option κ ↦ o.elim m x} :=
    ENNReal.summable_toReal (by rw [← h_meas_iUnion]; exact measure_ne_top μ_aug _)
  rw [hset_eq, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw_aug.aemeasurable MeasurableSet.of_discrete,
    hlaw_aug.map_eq, h_union, h_meas_iUnion,
    ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top μ_aug _]
  let c : ℝ := (∏ r, (p.weights (e r) : ℝ) ^ x r) / (∏ r, ((x r).factorial : ℝ))
  let f : ℕ → ℝ := fun m ↦
    (((m + ∑ r, x r).factorial : ℝ) / (m.factorial : ℝ)) *
      (1 - ∑ r, (p.weights (e r) : ℝ)) ^ m * P.real {ω | s * N ω = m + ∑ r, x r}
  have hterm : ∀ m : ℕ, μ_aug.real {fun o : Option κ ↦ o.elim m x} = c * f m := fun m ↦ by
    let ym : Option κ → ℕ := fun o ↦ o.elim m x
    rw [compoundMeasure_multinomial_real_singleton,
      TauCeti.Probability.multinomialWeightReal_def]
    have hsum_opt : ∑ o : Option κ, ym o = m + ∑ r, x r := by
      rw [Fintype.sum_option]; rfl
    have hprod_fact : (∏ o : Option κ, ((ym o).factorial : ℝ)) =
        (m.factorial : ℝ) * ∏ r, ((x r).factorial : ℝ) := by
      rw [Fintype.prod_option]; rfl
    have hprod_wt : (∏ o : Option κ, ((augSimplex p e).weights o : ℝ) ^ ym o) =
        (1 - ∑ r, (p.weights (e r) : ℝ)) ^ m * ∏ r, (p.weights (e r) : ℝ) ^ x r := by
      rw [Fintype.prod_option]
      simp only [ym, Option.elim_none, Option.elim_some, augSimplex_weights_none_coe,
        augSimplex_weights_some]
    have hcoeff : (Nat.multinomial Finset.univ ym : ℝ) =
        ((m + ∑ r, x r).factorial : ℝ) / ((m.factorial : ℝ) * ∏ r, ((x r).factorial : ℝ)) := by
      have hne : (m.factorial : ℝ) * ∏ r, ((x r).factorial : ℝ) ≠ 0 := by positivity
      apply (eq_div_iff hne).2
      rw [mul_comm, ← hprod_fact, ← hsum_opt]
      exact_mod_cast Nat.multinomial_spec Finset.univ ym
    have hprob_eq : (P.map N).real {n : ℕ | ∑ o : Option κ, ym o = n * s} =
        P.real {ω | s * N ω = m + ∑ r, x r} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hN MeasurableSet.of_discrete]
      congr 2
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsum_opt, mul_comm (N ω) s]
      exact eq_comm
    rw [hcoeff, hprod_wt, hprob_eq]
    dsimp [c, f]
    ring
  calc
    (∑' m : ℕ, (μ_aug {fun o : Option κ ↦ o.elim m x}).toReal)
      = ∑' m : ℕ, c * f m := tsum_congr hterm
    _ = c * ∑' m : ℕ, f m := by
      by_cases hc0 : c = 0
      · rw [hc0]
        simp
      · have hsumm_cf : Summable fun m ↦ c * f m := by simpa [hterm] using hsumm_lhs
        have hsumm_f : Summable f := by
          simpa [inv_mul_cancel_left₀ hc0] using hsumm_cf.mul_left c⁻¹
        exact hsumm_f.tsum_mul_left c

end Subvectors

/-! ### 4. Total Coordinate Sum, Binomial Conditional Law, and Note 3 (Items 7–8, Note 3) -/

section CoordinateSumAndNote3

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} {s : ℕ} {p : StdSimplex ℝ≥0 ι}

/-- **PGF of the total coordinate sum** (Theorem 2, item 7): for `|z| ≤ 1`,
`pgf (fun ω ↦ ∑ i, equalCompoundSum N Y ω i) P z = pgf (fun ω ↦ s * N ω) P z`. -/
theorem pgf_sum_equalCompoundSum_multinomial [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ ∑ i, equalCompoundSum N Y ω i) P z =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P z := by
  rw [pgf_sum_equalCompoundSum hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hz,
    HasLaw.vecPgf_eq (hY_law 0) (fun _ ↦ z), vecPgf_multinomialMeasure, pgf_mul_const_left]
  have hsum : ∑ i : ι, (p.weights i : ℝ) * z = z := by
    rw [← Finset.sum_mul]
    have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    rw [htot, one_mul]
  rw [hsum]

/-- **PMF of the total coordinate sum** (Theorem 2, item 7):
`P.real {ω | (∑ i, equalCompoundSum N Y ω i) = m} = P.real {ω | s * N ω = m}`. -/
theorem prob_sum_equalCompoundSum_multinomial [Fintype ι]
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P) (m : ℕ) :
    P.real {ω | (∑ i, equalCompoundSum N Y ω i) = m} = P.real {ω | s * N ω = m} := by
  refine measureReal_congr ?_
  filter_upwards [sum_equalCompoundSum_multinomial_ae hY_law] with ω hω
  rw [hω]

/-- **Binomial conditional law of a coordinate given the total sum** (Theorem 2, item 8):
for `j : ℕ` with `P {ω | (∑ r, equalCompoundSum N Y ω r) = j} ≠ 0`,
`(P[|(fun ω ↦ ∑ r, equalCompoundSum N Y ω r) ← j]).map (fun ω ↦ equalCompoundSum N Y ω i)`
equals `binomial j (p.multinomialCellProbability i)`. -/
theorem map_cond_equalCompoundSum_multinomial_given_sum [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.multinomialMeasure s p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) (j : ℕ)
    (hc : P {ω | (∑ r, equalCompoundSum N Y ω r) = j} ≠ 0) :
    (P[|(fun ω ↦ ∑ r, equalCompoundSum N Y ω r) ← j]).map (fun ω ↦ equalCompoundSum N Y ω i) =
      binomial j (p.multinomialCellProbability i) := by
  classical
  have hX : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  let S : Ω → ℕ := fun ω ↦ ∑ r, equalCompoundSum N Y ω r
  have hS : AEMeasurable S P :=
    (Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∑ r, v r)).comp_aemeasurable hX
  have hXi : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) (P[|S ← j]) := by
    rw [show P[|S ← j] = cond P (S ⁻¹' {j}) from rfl, ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable hX).restrict.smul_measure _
  have hP_sum_ne : P.real {ω | s * N ω = j} ≠ 0 := by
    rw [← prob_sum_equalCompoundSum_multinomial hY_law j]
    exact (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc
  let e : Unit ↪ ι := ⟨fun _ ↦ i, fun _ _ _ ↦ rfl⟩
  let X_aug : Ω → Option Unit → ℕ := fun ω o ↦
    match o with
    | some _ => equalCompoundSum N Y ω i
    | none => N ω * s - equalCompoundSum N Y ω i
  have hlaw_aug := hasLaw_equalCompoundSum_multinomial_subvector_aug hN hY_indep hY_law hNY e
  have hlaw_aug' : HasLaw X_aug
      (compoundMeasure (P.map N)
        (TauCeti.Probability.multinomialMeasure s (augSimplex p e))) P := by
    refine hlaw_aug.congr (Eventually.of_forall fun ω ↦ ?_)
    ext o
    cases o with
    | none =>
      change N ω * s - equalCompoundSum N Y ω i =
        N ω * s - ∑ u : Unit, equalCompoundSum N Y ω (e u)
      rw [Fintype.sum_unique]
      rfl
    | some u => rfl
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply_of_aemeasurable hXi (measurableSet_singleton m), binomial_singleton]
  by_cases hmj : m ≤ j
  · let y : Option Unit → ℕ := fun o ↦ o.elim (j - m) (fun _ ↦ m)
    have hae_inter : ((fun ω ↦ equalCompoundSum N Y ω i) ⁻¹' {m} ∩ S ⁻¹' {j}) =ᵐ[P]
        {ω | X_aug ω = y} := by
      filter_upwards [sum_equalCompoundSum_multinomial_ae hY_law] with ω hω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, S]
      constructor
      · rintro ⟨hm_eq, hj_eq⟩
        ext o
        cases o with
        | none =>
          simp only [X_aug, y, Option.elim_none]
          set a := equalCompoundSum N Y ω i
          set b := N ω * s
          have h1 : a = m := hm_eq
          have h2 : s * N ω = j := by rw [← hω]; exact hj_eq
          have h3 : b = s * N ω := mul_comm _ _
          omega
        | some _ =>
          change equalCompoundSum N Y ω i = m
          exact hm_eq
      · intro haug
        have hm_eq : equalCompoundSum N Y ω i = m := by
          simpa [X_aug, y] using congr_fun haug (some ())
        have hnone_eq : N ω * s - equalCompoundSum N Y ω i = j - m := by
          simpa [X_aug, y] using congr_fun haug none
        refine ⟨hm_eq, ?_⟩
        set a := equalCompoundSum N Y ω i
        set b := N ω * s
        have h1 : a = m := hm_eq
        have h2 : b - a = j - m := hnone_eq
        have h3 : ∑ r, equalCompoundSum N Y ω r = s * N ω := hω
        have h4 : b = s * N ω := mul_comm _ _
        have h5 : a ≤ ∑ r, equalCompoundSum N Y ω r :=
          Finset.single_le_sum (f := fun r ↦ equalCompoundSum N Y ω r)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
    have hcond_real : (P[|S ← j]).real ((fun ω ↦ equalCompoundSum N Y ω i) ⁻¹' {m}) =
        (j.choose m : ℝ) * (p.weights i : ℝ) ^ m * (1 - (p.weights i : ℝ)) ^ (j - m) := by
      rw [show P[|S ← j] = cond P (S ⁻¹' {j}) from rfl, ProbabilityTheory.cond,
        measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        Measure.restrict_apply₀' (hS.nullMeasurable (measurableSet_singleton j)),
        ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul,
        measureReal_congr hae_inter,
        measureReal_eq_map_singleton hlaw_aug'.aemeasurable y, hlaw_aug'.map_eq,
        compoundMeasure_multinomial_real_singleton]
      have hsum_y : ∑ o : Option Unit, y o = j := by
        rw [Fintype.sum_option, Fintype.sum_unique]
        dsimp [y]
        omega
      have hprob_y : (P.map N).real {n : ℕ | ∑ o : Option Unit, y o = n * s} =
          P.real {ω | s * N ω = j} := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply_of_aemeasurable hN MeasurableSet.of_discrete]
        congr 2
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsum_y]
        set k := N ω * s
        have hk : s * N ω = k := mul_comm _ _
        omega
      have hmult_y : (Nat.multinomial Finset.univ y : ℝ) = (j.choose m : ℝ) := by
        have hnat : Nat.multinomial Finset.univ y = j.choose m := by
          apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (j - m).factorial * m.factorial)
          have hspec : Nat.multinomial Finset.univ y *
              ((j - m).factorial * m.factorial) = j.factorial := by
            have hprod : (∏ o : Option Unit, (y o).factorial) =
                (j - m).factorial * m.factorial := by
              rw [Fintype.prod_option, Fintype.prod_unique]; rfl
            rw [mul_comm, ← hprod, ← hsum_y]
            exact Nat.multinomial_spec Finset.univ y
          have hchoose : j.choose m * ((j - m).factorial * m.factorial) = j.factorial := by
            rw [mul_comm ((j - m).factorial) (m.factorial), ← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hmj
          exact hspec.trans hchoose.symm
        exact_mod_cast hnat
      have hwt_y : TauCeti.Probability.multinomialWeightReal (augSimplex p e).weights y =
          (j.choose m : ℝ) * (p.weights i : ℝ) ^ m * (1 - (p.weights i : ℝ)) ^ (j - m) := by
        rw [TauCeti.Probability.multinomialWeightReal_def, hmult_y, Fintype.prod_option]
        simp only [y, Option.elim_none, Option.elim_some, Fintype.prod_unique,
          augSimplex_weights_none_coe, augSimplex_weights_some, Fintype.sum_unique]
        change (j.choose m : ℝ) *
          ((1 - (p.weights i : ℝ)) ^ (j - m) * (p.weights i : ℝ) ^ m) = _
        ring
      change (TauCeti.Probability.multinomialWeightReal (augSimplex p e).weights y *
        (P.map N).real {n : ℕ | ∑ o : Option Unit, y o = n * s}) /
        P.real {ω | S ω = j} = _
      have hS_eq : P.real {ω | S ω = j} = P.real {ω | s * N ω = j} :=
        prob_sum_equalCompoundSum_multinomial hY_law j
      rw [hwt_y, hprob_y, hS_eq, mul_div_cancel_right₀ _ hP_sum_ne]
    have h_ne_top : P[|S ← j] ((fun ω ↦ equalCompoundSum N Y ω i) ⁻¹' {m}) ≠ ∞ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal h_ne_top, ← measureReal_def, hcond_real]
    simp only [Convexity.StdSimplex.coe_multinomialCellProbability]
  · have hgt : j < m := Nat.lt_of_not_ge hmj
    have hempty : ((fun ω ↦ equalCompoundSum N Y ω i) ⁻¹' {m} ∩ S ⁻¹' {j}) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, S]
      rintro ⟨hm_eq, hj_eq⟩
      have hle := Finset.single_le_sum (f := fun r ↦ equalCompoundSum N Y ω r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [show P[|S ← j] = cond P (S ⁻¹' {j}) from rfl, ProbabilityTheory.cond,
      smul_apply, Measure.restrict_apply₀' (hS.nullMeasurable (measurableSet_singleton j)),
      hempty, measure_empty, smul_zero, Nat.choose_eq_zero_of_lt hgt]
    simp

/-- **Antidiagonal binomial identity** (Note 3, lines 484–504): for all `n s m : ℕ`,
`∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m, ∏ r : Fin n, s.choose (j r) =
(n * s).choose m`. -/
theorem sum_piAntidiag_prod_choose_eq_choose_mul (n s m : ℕ) :
    ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m, ∏ r : Fin n, s.choose (j r) =
      (n * s).choose m := by
  let pBool : StdSimplex ℝ≥0 Bool :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ : Bool ↦ (1 / 2 : ℝ≥0)
      nonneg := fun _ ↦ by simp
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_bool]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        norm_num }
  have hp_true : pBool.multinomialCellProbability true =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext
    simp [pBool]
  let ν := TauCeti.Probability.multinomialMeasure s pBool
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s pBool
  let evalHom : (Bool → ℕ) →+ ℕ :=
    { toFun := fun k ↦ k true
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heval_map : ν.map evalHom = binomial s ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [← hp_true]
    exact TauCeti.Probability.map_eval_multinomialMeasure s pBool true
  have hconv_eq : ((ν.convolutionPower n).map evalHom).real {m} =
      ((TauCeti.Probability.multinomialMeasure (n * s) pBool).map evalHom).real {m} := by
    rw [convolutionPower_multinomialMeasure]
  rw [map_convolutionPower_addMonoidHom ν evalHom Measurable.of_discrete n, heval_map] at hconv_eq
  have hrhs : ((TauCeti.Probability.multinomialMeasure (n * s) pBool).map evalHom).real {m} =
      (((n * s).choose m : ℝ) * (1 / 2 : ℝ) ^ (n * s)) := by
    have hbin : (TauCeti.Probability.multinomialMeasure (n * s) pBool).map evalHom =
        binomial (n * s) ⟨1 / 2, by norm_num, by norm_num⟩ := by
      rw [← hp_true]
      exact TauCeti.Probability.map_eval_multinomialMeasure (n * s) pBool true
    rw [hbin, measureReal_def, binomial_singleton, ENNReal.toReal_ofReal (by positivity)]
    have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    change ((n * s).choose m : ℝ) * (1 / 2 : ℝ) ^ m * (1 - (1 / 2 : ℝ)) ^ (n * s - m) = _
    rw [hsub, mul_assoc, ← pow_add]
    by_cases hms : m ≤ n * s
    · rw [Nat.add_sub_of_le hms]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hms)]
      simp
  let bHalf := binomial s ⟨1 / 2, by norm_num, by norm_num⟩
  have hlhs : (bHalf.convolutionPower n).real {m} =
      (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m,
        ∏ r : Fin n, (s.choose (j r) : ℝ)) * (1 / 2 : ℝ) ^ (n * s) := by
    have hsum_pi : (bHalf.convolutionPower n).real {m} =
        ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m,
          ∏ r : Fin n, bHalf.real {j r} := by
      rw [← (bHalf.hasLaw_sum_pi_convolutionPower n).map_eq,
        ← measureReal_eq_map_singleton Measurable.of_discrete.aemeasurable m]
      have hpre : {v : Fin n → ℕ | ∑ r : Fin n, v r = m} =
          ((Finset.piAntidiag (Finset.univ : Finset (Fin n)) m : Finset (Fin n → ℕ)) :
            Set (Fin n → ℕ)) := by
        ext v; simp [Finset.mem_piAntidiag]
      rw [hpre]
      have hfin : ∀ T : Finset (Fin n → ℕ),
          (Measure.pi fun _ : Fin n ↦ bHalf).real (T : Set (Fin n → ℕ)) =
            ∑ v ∈ T, (Measure.pi fun _ : Fin n ↦ bHalf).real {v} := fun T ↦ by
        classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.coe_insert, ← Set.singleton_union,
            measureReal_union (Set.disjoint_singleton_left.mpr ha) s.measurableSet,
            Finset.sum_insert ha, ih]
      rw [hfin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsing : ({j} : Set (Fin n → ℕ)) = Set.pi Set.univ fun r : Fin n ↦ {j r} := by
        ext v; simp [funext_iff]
      rw [measureReal_def, hsing, Measure.pi_pi, ENNReal.toReal_prod]
      rfl
    rw [hsum_pi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsum_j : ∑ r : Fin n, j r = m := (Finset.mem_piAntidiag.mp hj).1
    have hterm_r : ∀ r : Fin n,
        bHalf.real {j r} = (s.choose (j r) : ℝ) * (1 / 2 : ℝ) ^ s := fun r ↦ by
      rw [measureReal_def, binomial_singleton, ENNReal.toReal_ofReal (by positivity)]
      have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
      change (s.choose (j r) : ℝ) * (1 / 2 : ℝ) ^ (j r) * (1 - (1 / 2 : ℝ)) ^ (s - j r) = _
      rw [hsub, mul_assoc, ← pow_add]
      by_cases hjs : j r ≤ s
      · rw [Nat.add_sub_of_le hjs]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjs)]
        simp
    simp_rw [hterm_r, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul,
      mul_comm s n]
  rw [hlhs, hrhs] at hconv_eq
  have hpow_ne : (1 / 2 : ℝ) ^ (n * s) ≠ 0 := by positivity
  have hreal_eq := mul_right_cancel₀ hpow_ne hconv_eq
  exact_mod_cast hreal_eq

end CoordinateSumAndNote3

end Papers.arxiv_1612_02978

end

end
