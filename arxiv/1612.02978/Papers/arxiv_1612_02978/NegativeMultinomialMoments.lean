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
public import Papers.arxiv_1612_02978.NegativeMultinomialConditionals
import TauCeti.Probability.Distributions.NegativeMultinomial.Moments

/-!
# Moments, Correlations, and Fisher Index Comparative Statics of Compound NMn Sums

This module formalizes items 4 and 5 of Theorem 3 and the comparative-statics
monotonicity remarks of Section 3.2 (Note 2) and Section 4 for multivariate compound random sums
$X_N = \mathbf{1}_{\{N > 0\}} \sum_{m=0}^{N-1} Y_m$ with i.i.d. negative multinomial summands
$Y_m \sim \mathrm{NMn}(s, p_0, p)$ (`arXiv:1612.02978v1`), while re-exporting the bivariate
conditional and regression theorems from `NegativeMultinomialConditionals`:

1. **Marginal mean, variance, and Fisher dispersion index (Eq. (40))**:
   `integral_equalCompoundSum_negativeMultinomial_coord`,
   `variance_equalCompoundSum_negativeMultinomial_coord`, and
   `fisherIndex_equalCompoundSum_negativeMultinomial_coord`.
2. **Off-diagonal covariance and Pearson correlation (Eq. (41))**:
   `covariance_equalCompoundSum_negativeMultinomial_coords` and
   `pearsonCorr_equalCompoundSum_negativeMultinomial_coords`.
3. **Comparative statics of the Fisher dispersion index (Section 3.2 Note 2 & Section 4)**:
   strict monotonicity of `FI(X_{i,N})` in `FI(N)`, `s` (when `0 < Var[N; P]`), `p_i`, and
   `1 / p_0` (strict decrease in `p_0`, matching the denominator placement in Eq. (40)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1612_02978

/-! ### 1. Private Helpers for Negative Multinomial Moments and Conditional Series -/

section PrivateHelpers

private lemma identDistrib_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ι → ℕ} {μ : Measure (ι → ℕ)} (hY_law : ∀ m, HasLaw (Y m) μ P) (m : ℕ) :
    IdentDistrib (Y m) (Y 0) P P :=
  (hY_law m).identDistrib (hY_law 0)

private lemma memLp_two_summand_coord_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {Y : ℕ → Ω → ι → ℕ} {r p₀ : ℝ} {p : ι → ℝ≥0}
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure r p₀ p) P)
    (i : ι) :
    MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P := by
  have hmem := TauCeti.Probability.memLp_cast_apply_negativeMultinomialMeasure r p₀ p i
  rw [← (hY_law 0).map_eq] at hmem
  exact (memLp_map_measure_iff
    (Measurable.of_discrete (α := ι → ℕ) (β := ℝ)).aestronglyMeasurable
    (hY_law 0).aemeasurable).mp hmem

private lemma integral_summand_coord_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {Y : ℕ → Ω → ι → ℕ} {r p₀ : ℝ} {p : ι → ℝ≥0}
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure r p₀ p) P)
    (hr : 0 ≤ r) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (i : ι) :
    (∫ ω, (Y 0 ω i : ℝ) ∂P) = r * (p i : ℝ) / p₀ := by
  rw [← integral_map (hY_law 0).aemeasurable (f := fun k : ι → ℕ ↦ (k i : ℝ))
      (Measurable.of_discrete (α := ι → ℕ) (β := ℝ)).aestronglyMeasurable,
    (hY_law 0).map_eq]
  exact TauCeti.Probability.integral_cast_apply_negativeMultinomialMeasure hr hp₀ hp_sum i

private lemma variance_summand_coord_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {Y : ℕ → Ω → ι → ℕ} {r p₀ : ℝ} {p : ι → ℝ≥0}
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure r p₀ p) P)
    (hr : 0 ≤ r) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (i : ι) :
    Var[fun ω ↦ (Y 0 ω i : ℝ); P] = r * (p i : ℝ) * (p₀ + (p i : ℝ)) / p₀ ^ 2 := by
  change Var[(fun k : ι → ℕ ↦ (k i : ℝ)) ∘ Y 0; P] = _
  rw [← variance_map (Measurable.of_discrete (α := ι → ℕ) (β := ℝ)).aemeasurable
      (hY_law 0).aemeasurable,
    (hY_law 0).map_eq]
  exact TauCeti.Probability.variance_cast_apply_negativeMultinomialMeasure hr hp₀ hp_sum i

private lemma covariance_summand_coords_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {Y : ℕ → Ω → ι → ℕ} {r p₀ : ℝ} {p : ι → ℝ≥0}
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure r p₀ p) P)
    (hr : 0 ≤ r) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) {i j : ι} (hij : i ≠ j) :
    cov[fun ω ↦ (Y 0 ω i : ℝ), fun ω ↦ (Y 0 ω j : ℝ); P] =
      r * (p i : ℝ) * (p j : ℝ) / p₀ ^ 2 := by
  change cov[(fun k : ι → ℕ ↦ (k i : ℝ)) ∘ Y 0, (fun k : ι → ℕ ↦ (k j : ℝ)) ∘ Y 0; P] = _
  rw [← covariance_map
      (Measurable.of_discrete (α := ι → ℕ) (β := ℝ)).aestronglyMeasurable
      (Measurable.of_discrete (α := ι → ℕ) (β := ℝ)).aestronglyMeasurable
      (hY_law 0).aemeasurable,
    (hY_law 0).map_eq,
    TauCeti.Probability.covariance_cast_apply_negativeMultinomialMeasure hr hp₀ hp_sum i j]
  simp [hij]

end PrivateHelpers

/-! ### 2. Marginal Mean, Variance, Fisher Index, and Pairwise Correlation (Items 4–5) -/

section MomentsAndCorrelations

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

/-- **Theorem 3, Item 4 (marginal expectation)**: when `N` is integrable,
`∫ ω, equalCompoundSum N Y ω i ∂P = s * (p i / p₀) * ∫ ω, N ω ∂P`. -/
theorem integral_equalCompoundSum_negativeMultinomial_coord [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P) (i : ι) :
    (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P) =
      (s : ℝ) * ((p i : ℝ) / p₀) * ∫ ω, (N ω : ℝ) ∂P := by
  have hYi_Lp := memLp_two_summand_coord_of_hasLaw hY_law i
  rw [integral_equalCompoundSum_coord hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hN_int
      (hYi_Lp.integrable one_le_two),
    integral_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i]
  ring

/-- **Theorem 3, Item 4 (marginal variance)**: when `N` has finite second moment and `0 < p i`,
`Var[equalCompoundSum N Y · i; P]` equals
`s * (p i ^ 2 / p₀ ^ 2) * (s * Var[N; P] + (1 + p₀ / p i) * E[N])`. -/
theorem variance_equalCompoundSum_negativeMultinomial_coord [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) {i : ι} (hpi : 0 < (p i : ℝ)) :
    Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P] =
      (s : ℝ) * ((p i : ℝ) ^ 2 / p₀ ^ 2) *
        ((s : ℝ) * Var[fun ω ↦ (N ω : ℝ); P] +
          (1 + p₀ / (p i : ℝ)) * ∫ ω, (N ω : ℝ) ∂P) := by
  have hYi_Lp := memLp_two_summand_coord_of_hasLaw hY_law i
  rw [variance_equalCompoundSum_coord hN hY_indep (identDistrib_of_hasLaw hY_law) hNY hN_Lp hYi_Lp,
    integral_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i,
    variance_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i]
  field_simp [hp₀.ne', hpi.ne']
  ring

/-- **Theorem 3, Item 4 (Eq. (40))**: when `N` has finite second moment with `0 < E[N]`,
`0 < s`, and `0 < (p i : ℝ)`, the Fisher dispersion index of `equalCompoundSum N Y · i` equals
`1 + (p i / p₀) * (s * fisherIndex N P + 1)`. -/
theorem fisherIndex_equalCompoundSum_negativeMultinomial_coord [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P)
    {i : ι} (hpi : 0 < (p i : ℝ)) :
    fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P =
      1 + ((p i : ℝ) / p₀) * ((s : ℝ) * fisherIndex (fun ω ↦ (N ω : ℝ)) P + 1) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hYi_Lp := memLp_two_summand_coord_of_hasLaw hY_law i
  have hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P := by
    rw [integral_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i]
    positivity
  rw [fisherIndex_equalCompoundSum_coord hN hY_indep (identDistrib_of_hasLaw hY_law) hNY
      hN_Lp hYi_Lp hEN hEYi,
    fisherIndex_def (fun ω ↦ (Y 0 ω i : ℝ)) P,
    integral_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i,
    variance_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i]
  field_simp [hp₀.ne', hpi.ne', hs_pos.ne']
  ring

/-- **Theorem 3, Item 5 (off-diagonal coordinate covariance)**: for `i ≠ j` and `MemLp N 2 P`,
`cov[equalCompoundSum N Y · i, equalCompoundSum N Y · j; P] =
  s * (p i * p j / p₀ ^ 2) * (s * Var[N; P] + E[N])`. -/
theorem covariance_equalCompoundSum_negativeMultinomial_coords [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) {i j : ι} (hij : i ≠ j) :
    cov[fun ω ↦ (equalCompoundSum N Y ω i : ℝ),
        fun ω ↦ (equalCompoundSum N Y ω j : ℝ); P] =
      (s : ℝ) * ((p i : ℝ) * (p j : ℝ) / p₀ ^ 2) *
        ((s : ℝ) * Var[fun ω ↦ (N ω : ℝ); P] + ∫ ω, (N ω : ℝ) ∂P) := by
  have hYi_Lp := memLp_two_summand_coord_of_hasLaw hY_law i
  have hYj_Lp := memLp_two_summand_coord_of_hasLaw hY_law j
  rw [covariance_equalCompoundSum_coords hN hY_indep (identDistrib_of_hasLaw hY_law) hNY
      hN_Lp hYi_Lp hYj_Lp,
    covariance_summand_coords_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum hij,
    integral_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum i,
    integral_summand_coord_of_hasLaw hY_law (Nat.cast_nonneg s) hp₀ hp_sum j]
  field_simp [hp₀.ne']
  ring

/-- **Theorem 3, Item 5 (Eq. (41))**: for `i ≠ j`, `0 < s`, `0 < E[N]`,
`0 < (p i : ℝ)`, and `0 < (p j : ℝ)`, the Pearson correlation between `equalCompoundSum N Y · i`
and `equalCompoundSum N Y · j` equals
`√(((FI(X_{i,N}) - 1) * (FI(X_{j,N}) - 1)) / (FI(X_{i,N}) * FI(X_{j,N})))`. -/
theorem pearsonCorr_equalCompoundSum_negativeMultinomial_coords [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P)
    {i j : ι} (hij : i ≠ j) (hpi : 0 < (p i : ℝ)) (hpj : 0 < (p j : ℝ)) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P =
      Real.sqrt
        (((fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P - 1) *
            (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P - 1)) /
          (fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P *
            fisherIndex (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hVN_nonneg : 0 ≤ Var[fun ω ↦ (N ω : ℝ); P] := variance_nonneg _ P
  have hFI_N_nonneg : 0 ≤ fisherIndex (fun ω ↦ (N ω : ℝ)) P := fisherIndex_nonneg _ P hEN.le
  rw [pearsonCorr_def,
    covariance_equalCompoundSum_negativeMultinomial_coords hN hY_indep hY_law hNY hp₀ hp_sum
      hN_Lp hij,
    variance_equalCompoundSum_negativeMultinomial_coord hN hY_indep hY_law hNY hp₀ hp_sum
      hN_Lp hpi,
    variance_equalCompoundSum_negativeMultinomial_coord hN hY_indep hY_law hNY hp₀ hp_sum
      hN_Lp hpj,
    fisherIndex_equalCompoundSum_negativeMultinomial_coord hN hY_indep hY_law hNY hs hp₀ hp_sum
      hN_Lp hEN hpi,
    fisherIndex_equalCompoundSum_negativeMultinomial_coord hN hY_indep hY_law hNY hs hp₀ hp_sum
      hN_Lp hEN hpj,
    fisherIndex_def]
  set VN := Var[fun ω ↦ (N ω : ℝ); P]
  set EN := ∫ ω, (N ω : ℝ) ∂P
  have hQ_pos : 0 < (s : ℝ) * VN + EN :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs_pos.le hVN_nonneg) hEN
  have hQi_pos : 0 < (s : ℝ) * VN + (1 + p₀ / (p i : ℝ)) * EN :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs_pos.le hVN_nonneg)
      (mul_pos (by positivity) hEN)
  have hQj_pos : 0 < (s : ℝ) * VN + (1 + p₀ / (p j : ℝ)) * EN :=
    add_pos_of_nonneg_of_pos (mul_nonneg hs_pos.le hVN_nonneg)
      (mul_pos (by positivity) hEN)
  have hnum_nonneg : 0 ≤ (s : ℝ) * ((p i : ℝ) * (p j : ℝ) / p₀ ^ 2) * ((s : ℝ) * VN + EN) := by
    positivity
  have hden_pos : 0 <
      ((s : ℝ) * ((p i : ℝ) ^ 2 / p₀ ^ 2) * ((s : ℝ) * VN + (1 + p₀ / (p i : ℝ)) * EN)) *
      ((s : ℝ) * ((p j : ℝ) ^ 2 / p₀ ^ 2) * ((s : ℝ) * VN + (1 + p₀ / (p j : ℝ)) * EN)) := by
    positivity
  have hnum_sq :
      (s : ℝ) * ((p i : ℝ) * (p j : ℝ) / p₀ ^ 2) * ((s : ℝ) * VN + EN) =
        Real.sqrt
          (((s : ℝ) * ((p i : ℝ) * (p j : ℝ) / p₀ ^ 2) * ((s : ℝ) * VN + EN)) ^ 2) :=
    (Real.sqrt_sq hnum_nonneg).symm
  rw [hnum_sq, ← Real.sqrt_mul (by positivity), ← Real.sqrt_div (sq_nonneg _)]
  congr 1
  have h1i : 1 + (p i : ℝ) / p₀ * ((s : ℝ) * (VN / EN) + 1) - 1 =
      (p i : ℝ) / p₀ * ((s : ℝ) * (VN / EN) + 1) := by ring
  have h1j : 1 + (p j : ℝ) / p₀ * ((s : ℝ) * (VN / EN) + 1) - 1 =
      (p j : ℝ) / p₀ * ((s : ℝ) * (VN / EN) + 1) := by ring
  rw [h1i, h1j]
  have hfi_pos : 0 < 1 + (p i : ℝ) / p₀ * ((s : ℝ) * (VN / EN) + 1) := by
    have : 0 ≤ VN / EN := div_nonneg hVN_nonneg hEN.le
    positivity
  have hfj_pos : 0 < 1 + (p j : ℝ) / p₀ * ((s : ℝ) * (VN / EN) + 1) := by
    have : 0 ≤ VN / EN := div_nonneg hVN_nonneg hEN.le
    positivity
  field_simp [hp₀.ne', hpi.ne', hpj.ne', hs_pos.ne', hEN.ne', hQi_pos.ne', hQj_pos.ne',
    hfi_pos.ne', hfj_pos.ne']
  ring

end MomentsAndCorrelations

/-! ### 3. Comparative Statics of the Compound Negative Multinomial Fisher Index (Section 4) -/

section ComparativeStatics

variable {Ω₁ Ω₂ ι₁ ι₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {N₁ : Ω₁ → ℕ} {Y₁ : ℕ → Ω₁ → ι₁ → ℕ} {N₂ : Ω₂ → ℕ} {Y₂ : ℕ → Ω₂ → ι₂ → ℕ}

/-- **Section 3.2 Note 2 & Section 4 (Eq. (40) monotonicity in `FI(N)`)**: for fixed
negative multinomial parameters `(s, p₀, p_i)` with `0 < s` and `0 < p_i`, strictly increasing
`fisherIndex N` strictly increases `fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_negativeMultinomial_coord_lt_of_count_lt
    [Fintype ι₁] [Fintype ι₂] {s : ℕ} {p₀₁ p₀₂ : ℝ} {p₁ : ι₁ → ℝ≥0} {p₂ : ι₂ → ℝ≥0}
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_law : ∀ m,
      HasLaw (Y₁ m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀₁ p₁) P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_law : ∀ m,
      HasLaw (Y₂ m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀₂ p₂) P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hs : 0 < s) (hp₀₁ : 0 < p₀₁) (hp₁_sum : p₀₁ + ∑ i, (p₁ i : ℝ) = 1)
    (hp₀₂ : 0 < p₀₂) (hp₂_sum : p₀₂ + ∑ i, (p₂ i : ℝ) = 1)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂)
    {i₁ : ι₁} {i₂ : ι₂} (hpi₁ : 0 < (p₁ i₁ : ℝ))
    (hp₀_eq : p₀₁ = p₀₂) (hpi_eq : (p₁ i₁ : ℝ) = (p₂ i₂ : ℝ))
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  have hpi₂ : 0 < (p₂ i₂ : ℝ) := hpi_eq ▸ hpi₁
  rw [fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₁ hY₁_indep hY₁_law hNY₁
      hs hp₀₁ hp₁_sum hN₁_Lp hEN₁ hpi₁,
    fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₂ hY₂_indep hY₂_law hNY₂
      hs hp₀₂ hp₂_sum hN₂_Lp hEN₂ hpi₂,
    hp₀_eq, hpi_eq]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hratio_pos : 0 < (p₂ i₂ : ℝ) / p₀₂ := div_pos hpi₂ hp₀₂
  have h1 : (s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1 <
      (s : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ + 1 := by
    nlinarith
  have h2 := mul_lt_mul_of_pos_left h1 hratio_pos
  linarith

/-- **Section 3.2 Note 2 & Section 4 (Eq. (40) monotonicity in `s`)**: when
`0 < Var[N₂; P₂]`, strictly increasing the negative multinomial stopping parameter `s` (with
nondecreasing `FI(N)`) strictly increases `fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_negativeMultinomial_coord_lt_of_trials_lt
    [Fintype ι₁] [Fintype ι₂] {s₁ s₂ : ℕ} {p₀₁ p₀₂ : ℝ} {p₁ : ι₁ → ℝ≥0} {p₂ : ι₂ → ℝ≥0}
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_law : ∀ m,
      HasLaw (Y₁ m) (TauCeti.Probability.negativeMultinomialMeasure (s₁ : ℝ) p₀₁ p₁) P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_law : ∀ m,
      HasLaw (Y₂ m) (TauCeti.Probability.negativeMultinomialMeasure (s₂ : ℝ) p₀₂ p₂) P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hp₀₁ : 0 < p₀₁) (hp₁_sum : p₀₁ + ∑ i, (p₁ i : ℝ) = 1)
    (hp₀₂ : 0 < p₀₂) (hp₂_sum : p₀₂ + ∑ i, (p₂ i : ℝ) = 1)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂)
    (hVN₂ : 0 < Var[fun ω ↦ (N₂ ω : ℝ); P₂])
    {i₁ : ι₁} {i₂ : ι₂} (hpi₁ : 0 < (p₁ i₁ : ℝ))
    (hp₀_eq : p₀₁ = p₀₂) (hpi_eq : (p₁ i₁ : ℝ) = (p₂ i₂ : ℝ))
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ ≤ fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  have hs₂ : 0 < s₂ := Nat.lt_trans hs₁ hs
  have hpi₂ : 0 < (p₂ i₂ : ℝ) := hpi_eq ▸ hpi₁
  rw [fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₁ hY₁_indep hY₁_law hNY₁
      hs₁ hp₀₁ hp₁_sum hN₁_Lp hEN₁ hpi₁,
    fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₂ hY₂_indep hY₂_law hNY₂
      hs₂ hp₀₂ hp₂_sum hN₂_Lp hEN₂ hpi₂,
    hp₀_eq, hpi_eq]
  have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs_lt : (s₁ : ℝ) < (s₂ : ℝ) := Nat.cast_lt.mpr hs
  have hFI₂_pos : 0 < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ := by
    rw [fisherIndex_def]
    exact div_pos hVN₂ hEN₂
  have hratio_pos : 0 < (p₂ i₂ : ℝ) / p₀₂ := div_pos hpi₂ hp₀₂
  have hprod : (s₁ : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ <
      (s₂ : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ :=
    (mul_le_mul_of_nonneg_left hFI_N hs₁_pos.le).trans_lt (mul_lt_mul_of_pos_right hs_lt hFI₂_pos)
  have h2 := mul_lt_mul_of_pos_left (by linarith :
    (s₁ : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1 <
      (s₂ : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ + 1) hratio_pos
  linarith

/-- **Section 3.2 Note 2 & Section 4 (Eq. (40) strict anti-monotonicity in `p₀`)**: since
`p₀` appears in the denominator of `FI(X_{i,N}) = 1 + (p_i / p₀) * (s * FI(N) + 1)`, strictly
decreasing `p₀` (`0 < p₀₂ < p₀₁`, with `p_i`, `s`, and `FI(N)` held nondecreasing) strictly
increases `fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_negativeMultinomial_coord_lt_of_p0_lt
    [Fintype ι₁] [Fintype ι₂] {s : ℕ} {p₀₁ p₀₂ : ℝ} {p₁ : ι₁ → ℝ≥0} {p₂ : ι₂ → ℝ≥0}
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_law : ∀ m,
      HasLaw (Y₁ m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀₁ p₁) P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_law : ∀ m,
      HasLaw (Y₂ m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀₂ p₂) P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hs : 0 < s) (hp₀₂ : 0 < p₀₂) (hp₀_lt : p₀₂ < p₀₁)
    (hp₁_sum : p₀₁ + ∑ i, (p₁ i : ℝ) = 1) (hp₂_sum : p₀₂ + ∑ i, (p₂ i : ℝ) = 1)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂)
    {i₁ : ι₁} {i₂ : ι₂} (hpi₁ : 0 < (p₁ i₁ : ℝ))
    (hpi_eq : (p₁ i₁ : ℝ) = (p₂ i₂ : ℝ))
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ ≤ fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  have hp₀₁ : 0 < p₀₁ := hp₀₂.trans hp₀_lt
  have hpi₂ : 0 < (p₂ i₂ : ℝ) := hpi_eq ▸ hpi₁
  rw [fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₁ hY₁_indep hY₁_law hNY₁
      hs hp₀₁ hp₁_sum hN₁_Lp hEN₁ hpi₁,
    fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₂ hY₂_indep hY₂_law hNY₂
      hs hp₀₂ hp₂_sum hN₂_Lp hEN₂ hpi₂,
    hpi_eq]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hFI₁_nonneg : 0 ≤ fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ := fisherIndex_nonneg _ P₁ hEN₁.le
  have hfac₁_pos : 0 < (s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1 := by positivity
  have hratio_pos : 0 < (p₂ i₂ : ℝ) / p₀₂ := div_pos hpi₂ hp₀₂
  have hratio_lt : (p₂ i₂ : ℝ) / p₀₁ < (p₂ i₂ : ℝ) / p₀₂ :=
    div_lt_div_of_pos_left hpi₂ hp₀₂ hp₀_lt
  have hfac_le : (s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1 ≤
      (s : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ + 1 := by nlinarith
  have hprod : ((p₂ i₂ : ℝ) / p₀₁) * ((s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1) <
      ((p₂ i₂ : ℝ) / p₀₂) * ((s : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ + 1) :=
    (mul_lt_mul_of_pos_right hratio_lt hfac₁_pos).trans_le
      (mul_le_mul_of_nonneg_left hfac_le hratio_pos.le)
  linarith

/-- **Section 3.2 Note 2 & Section 4 (Eq. (40) monotonicity in `p_i`)**: strictly increasing
the category weight `p_i` (with `p₀`, `s`, and `FI(N)` held nondecreasing) strictly increases
`fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_negativeMultinomial_coord_lt_of_pi_lt
    [Fintype ι₁] [Fintype ι₂] {s : ℕ} {p₀₁ p₀₂ : ℝ} {p₁ : ι₁ → ℝ≥0} {p₂ : ι₂ → ℝ≥0}
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_law : ∀ m,
      HasLaw (Y₁ m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀₁ p₁) P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_law : ∀ m,
      HasLaw (Y₂ m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀₂ p₂) P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hs : 0 < s) (hp₀₁ : 0 < p₀₁) (hp₁_sum : p₀₁ + ∑ i, (p₁ i : ℝ) = 1)
    (hp₀₂ : 0 < p₀₂) (hp₂_sum : p₀₂ + ∑ i, (p₂ i : ℝ) = 1)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂)
    {i₁ : ι₁} {i₂ : ι₂} (hpi₁ : 0 < (p₁ i₁ : ℝ))
    (hp₀_eq : p₀₁ = p₀₂) (hpi_lt : (p₁ i₁ : ℝ) < (p₂ i₂ : ℝ))
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ ≤ fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  have hpi₂ : 0 < (p₂ i₂ : ℝ) := hpi₁.trans hpi_lt
  rw [fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₁ hY₁_indep hY₁_law hNY₁
      hs hp₀₁ hp₁_sum hN₁_Lp hEN₁ hpi₁,
    fisherIndex_equalCompoundSum_negativeMultinomial_coord hN₂ hY₂_indep hY₂_law hNY₂
      hs hp₀₂ hp₂_sum hN₂_Lp hEN₂ hpi₂,
    hp₀_eq]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hFI₁_nonneg : 0 ≤ fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ := fisherIndex_nonneg _ P₁ hEN₁.le
  have hfac₁_pos : 0 < (s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1 := by positivity
  have hratio_pos : 0 < (p₂ i₂ : ℝ) / p₀₂ := div_pos hpi₂ hp₀₂
  have hratio_lt : (p₁ i₁ : ℝ) / p₀₂ < (p₂ i₂ : ℝ) / p₀₂ :=
    div_lt_div_of_pos_right hpi_lt hp₀₂
  have hfac_le : (s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1 ≤
      (s : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ + 1 := by nlinarith
  have hprod : ((p₁ i₁ : ℝ) / p₀₂) * ((s : ℝ) * fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ + 1) <
      ((p₂ i₂ : ℝ) / p₀₂) * ((s : ℝ) * fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ + 1) :=
    (mul_lt_mul_of_pos_right hratio_lt hfac₁_pos).trans_le
      (mul_le_mul_of_nonneg_left hfac_le hratio_pos.le)
  linarith

end ComparativeStatics

end Papers.arxiv_1612_02978

end

end
