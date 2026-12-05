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

public import Papers.arxiv_1612_02978.Defs

import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Moments.ConvolutionPower
import TauCeti.Probability.Moments.Mixture

/-!
# Moments, Dispersion Indices, and Coordinate Correlations of Multivariate Compound Random Sums

This module formalizes the general first- and second-moment theory, dispersion identities,
coordinate-to-count correlations, pairwise coordinate covariances and correlations, and
comparative-statics monotonicity laws for multivariate discrete compound random sums with an
equal number of summands (`arXiv:1612.02978v1`, Section 1 and Section 2):

1. **Integrability, $L^2$ preservation, and Wald expectations**: preservation of integrability and
   square-integrability for each coordinate of `equalCompoundSum`, unconditional
   Wald expectation `∫ X_{i,N} = (∫ N) * (∫ Y_{0,i})`, and conditional expectation given `{N = n}`.
2. **Marginal variance, Fisher index, and count correlation**: Wald's variance decomposition,
   additivity of the Fisher dispersion index `FI(X_{i,N}) = FI(N) * E[Y_{0,i}] + FI(Y_{0,i})`,
   covariance `cov(X_{i,N}, N) = E[Y_{0,i}] * Var(N)`, and both representations of
   `pearsonCorr X_{i,N} N P` in terms of moments and `(FI(N), CV(Y_{0,i}))`.
3. **Pairwise coordinate covariance and correlation**: the bivariate compound covariance identity
   `cov(X_{i,N}, X_{j,N}) = E[N] * cov(Y_{0,i}, Y_{0,j}) + E[Y_{0,i}] * E[Y_{0,j}] * Var(N)`, the
   repaired moment-level and `(jointCoeffVar, coeffVar, fisherIndex)` correlation formulas, and
   concrete binomial–multinomial counterexamples documenting the two printed discrepancies in
   Eq. (18).
4. **Monotonicity of dispersion and count correlation**: comparative statics of `FI(X_{i,N})` in
   `(FI(N), E[Y_{0,i}], FI(Y_{0,i}))` and of `pearsonCorr X_{i,N} N P` in `CV(Y_{0,i})` and
   `FI(N)`.

## Main declarations

* `integrable_equalCompoundSum_coord`,
  `memLp_two_equalCompoundSum_coord`: integrability and $L^2$ preservation for
  coordinates of `equalCompoundSum N Y`.
* `integral_equalCompoundSum_coord`,
  `integrable_cond_equalCompoundSum_coord_given_count`,
  `cond_integral_equalCompoundSum_coord_given_count`: unconditional and
  count-conditioned Wald expectation identities.
* `variance_equalCompoundSum_coord`,
  `variance_equalCompoundSum_coord_pos_of_count`,
  `variance_equalCompoundSum_coord_pos_of_summand`,
  `fisherIndex_equalCompoundSum_coord`: marginal variance, positivity criteria,
  and Fisher dispersion index of a compound coordinate.
* `covariance_equalCompoundSum_coord_count`,
  `pearsonCorr_equalCompoundSum_coord_count`,
  `pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex`: covariance and
  Pearson correlation between a compound coordinate and the summand count `N`.
* `covariance_equalCompoundSum_coords`,
  `pearsonCorr_equalCompoundSum_coords`,
  `pearsonCorr_equalCompoundSum_coords_eq_jointCoeffVar`,
  `coeffVar_sq_add_fisherIndex_pos`: pairwise coordinate
  covariance, repaired Pearson correlation formulas, and denominator positivity.
* `corelationX_printed_second_summand_counterexample`,
  `corelationX_printed_jointCoeffVar_counterexample`: concrete `Fin 2`
  binomial–multinomial witnesses refuting the literal printed forms of Eq. (18).
* `fisherIndex_equalCompoundSum_coord_mono`,
  `fisherIndex_equalCompoundSum_coord_lt_of_count_lt`,
  `fisherIndex_equalCompoundSum_coord_lt_of_summand_mean_lt`,
  `fisherIndex_equalCompoundSum_coord_lt_of_summand_lt`: monotonicity of the
  compound Fisher index in `FI(N)`, `E[Y_{0,i}]`, and `FI(Y_{0,i})`.
* `sqrt_div_add_sq_lt_of_lt_right`,
  `sqrt_div_add_sq_lt_of_lt_left`,
  `pearsonCorr_equalCompoundSum_coord_count_lt_of_coeffVar_lt`,
  `pearsonCorr_equalCompoundSum_coord_count_lt_of_fisherIndex_lt`,
  `note2_fisherIndex_count_counterexample`: strict anti-monotonicity in
  `CV(Y_{0,i})` and strict monotonicity in `FI(N)` for the coordinate-to-count correlation.

## Source correspondence

* `Pliska2016.tex`, Section 1, Eq. (2) (line 95):
  `covariance_equalCompoundSum_coords`.
* `Pliska2016.tex`, Section 2, Eq. (11) (lines 158–161):
  `integrable_equalCompoundSum_coord`,
  `integral_equalCompoundSum_coord`,
  `integrable_cond_equalCompoundSum_coord_given_count`,
  `cond_integral_equalCompoundSum_coord_given_count`.
* `Pliska2016.tex`, Section 2, Eq. (12) (lines 162–165):
  `memLp_two_equalCompoundSum_coord`,
  `variance_equalCompoundSum_coord`,
  `fisherIndex_equalCompoundSum_coord`.
* `Pliska2016.tex`, Section 2, Eq. (13) (lines 166–168):
  `covariance_equalCompoundSum_coord_count`.
* `Pliska2016.tex`, Section 2, Eq. (14) (lines 169–172):
  `pearsonCorr_equalCompoundSum_coord_count`,
  `pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex`.
* `Pliska2016.tex`, Section 2, Eq. (18) (lines 189–193):
  `pearsonCorr_equalCompoundSum_coords`,
  `pearsonCorr_equalCompoundSum_coords_eq_jointCoeffVar`,
  `corelationX_printed_second_summand_counterexample`,
  `corelationX_printed_jointCoeffVar_counterexample`.
* `Pliska2016.tex`, Section 2, Notes 1–2 (lines 268–271):
  `fisherIndex_equalCompoundSum_coord_mono`,
  `fisherIndex_equalCompoundSum_coord_lt_of_count_lt`,
  `fisherIndex_equalCompoundSum_coord_lt_of_summand_mean_lt`,
  `fisherIndex_equalCompoundSum_coord_lt_of_summand_lt`,
  `sqrt_div_add_sq_lt_of_lt_right`,
  `sqrt_div_add_sq_lt_of_lt_left`,
  `pearsonCorr_equalCompoundSum_coord_count_lt_of_coeffVar_lt`,
  `pearsonCorr_equalCompoundSum_coord_count_lt_of_fisherIndex_lt`,
  `note2_fisherIndex_count_counterexample`.

## Formalization notes

* `Pliska2016.tex` (`arXiv:1612.02978v1`), Section 2, Eq. (18) (lines 190–193):
  (a) In the first displayed equality (line 191), the numerator writes `cov(Y_{i1}, Y_{i2})`
  (comparing independent first and second summands, whose covariance vanishes) instead of
  `cov(Y_{i1}, Y_{j1})` (coordinates `i` and `j` of the same summand vector, cf. Eq. (2)
  on line 95). Repaired in `pearsonCorr_equalCompoundSum_coords`; refuted as
  printed by `corelationX_printed_second_summand_counterexample`.
  (b) In the second displayed equality (line 193), writing `[CV(Y_{i1}, Y_{i2})]^2 + FI N` in the
  numerator (with `CV(X, Y) = √(cov(X, Y) / (E X * E Y))` from line 74) requires both replacing
  `Y_{i2}` by `Y_{j1}` and assuming `0 ≤ cov(Y_{i1}, Y_{j1})`: for negatively correlated summands
  such as the multinomial case in Section 3.1, `pearsonCorr` can be strictly negative (`-1/3`),
  whereas `(c^2 + FI N) / √(...)` is strictly positive for every real `c` whenever `FI N > 0`.
  Repaired under `0 ≤ cov[...]` in
  `pearsonCorr_equalCompoundSum_coords_eq_jointCoeffVar`; refuted across all
  `c : ℝ` by `corelationX_printed_jointCoeffVar_counterexample`.
* `Pliska2016.tex` (`arXiv:1612.02978v1`), Section 2, Note 2 (lines 270–271; repeated in Section 4,
  line 699): states that `cor(X_{iN}, N) = √(FI N / (FI N + (CV Y_{i1})^2))` decreases with
  increments of `FI N` or `CV Y_{i1}`. While it strictly decreases as `CV Y_{i1}` increases for
  `FI N > 0` (`sqrt_div_add_sq_lt_of_lt_right`,
  `pearsonCorr_equalCompoundSum_coord_count_lt_of_coeffVar_lt`), for positive
  summand variation `CV Y_{i1} > 0` the expression strictly **increases** as `FI N` increases
  (`sqrt_div_add_sq_lt_of_lt_left`,
  `pearsonCorr_equalCompoundSum_coord_count_lt_of_fisherIndex_lt`,
  `note2_fisherIndex_count_counterexample`).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1612_02978

/-! ### 1. Private Mixture and Law-Transport Helpers -/

section PrivateHelpers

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

private lemma hasLaw_equalCompoundSum_comp {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α] {P : Measure Ω}
    {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ} (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {ψ : (ι → ℕ) → α} (hψ : Measurable ψ) :
    HasLaw (equalCompoundSum N (fun m ω ↦ ψ (Y m ω)))
      (compoundMeasure (P.map N) (P.map (fun ω ↦ ψ (Y 0 ω)))) P := by
  have hZ_indep : iIndepFun (fun m ω ↦ ψ (Y m ω)) P :=
    hY_indep.comp (fun _ ↦ ψ) (fun _ ↦ hψ)
  have hZ_ident : ∀ m, IdentDistrib (fun ω ↦ ψ (Y m ω)) (fun ω ↦ ψ (Y 0 ω)) P P :=
    fun m ↦ (hY_ident m).comp hψ
  have hψ_seq : Measurable (fun seq : ℕ → ι → ℕ ↦ fun m : ℕ ↦ ψ (seq m)) :=
    measurable_pi_iff.mpr fun m ↦ hψ.comp (measurable_pi_apply m)
  have hNZ : IndepFun N (fun ω m ↦ ψ (Y m ω)) P :=
    hNY.comp measurable_id hψ_seq
  exact hasLaw_equalCompoundSum hN hZ_indep hZ_ident hNZ

private lemma aemeasurable_summand_coord {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ι → ℕ} (hZ : AEMeasurable Z P) (i : ι) :
    AEMeasurable (fun ω ↦ (Z ω i : ℝ)) P := by
  let φ : (ι → ℕ) → ℝ := fun v ↦ (v i : ℝ)
  have hφ : Measurable φ := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  exact hφ.comp_aemeasurable hZ

private lemma hasLaw_equalCompoundSum_coord_real {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) :
    HasLaw (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
      (compoundMeasure (P.map N) (P.map (fun ω ↦ (Y 0 ω i : ℝ)))) P := by
  let φ : (ι → ℕ) → ℝ := fun v ↦ (v i : ℝ)
  have hφ : Measurable φ := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  refine (hasLaw_equalCompoundSum_comp hN hY_indep hY_ident hNY hφ).congr
    (Eventually.of_forall fun ω ↦ ?_)
  simp [φ, equalCompoundSum_apply]

private lemma integrable_id_compoundMeasure_real {ρ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hρ : Integrable (fun n : ℕ ↦ (n : ℝ)) ρ) (hν : Integrable (id : ℝ → ℝ) ν) :
    Integrable (id : ℝ → ℝ) (compoundMeasure ρ ν) := by
  rw [compoundMeasure_def]
  have hK : Measurable ν.convolutionPower := measurable_of_countable _
  rw [Measure.integrable_bind_iff hK aestronglyMeasurable_id]
  refine ⟨Eventually.of_forall (Measure.integrable_id_convolutionPower hν), ?_⟩
  have hν1 : MemLp (id : ℝ → ℝ) (ENNReal.ofReal 1) ν := by
    simpa using memLp_one_iff_integrable.mpr hν
  refine (hρ.mul_const (∫ x : ℝ, ‖x‖ ∂ν)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun n ↦ ?_)
  dsimp only [id_eq]
  have hnonneg : 0 ≤ ∫ x : ℝ, ‖x‖ ∂ν.convolutionPower n :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg]
  have hbound := Measure.integral_norm_rpow_convolutionPower_le (μ := ν) (p := 1) le_rfl hν1 n
  simpa only [Real.rpow_one] using hbound

private lemma integral_id_compoundMeasure_real {ρ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hρ : Integrable (fun n : ℕ ↦ (n : ℝ)) ρ) (hν : Integrable (id : ℝ → ℝ) ν) :
    ∫ x : ℝ, x ∂compoundMeasure ρ ν = (∫ n : ℕ, (n : ℝ) ∂ρ) * ∫ x : ℝ, x ∂ν := by
  have hint : Integrable (fun x : ℝ ↦ x) (ρ.bind ν.convolutionPower) := by
    rw [← compoundMeasure_def]
    exact integrable_id_compoundMeasure_real hρ hν
  rw [compoundMeasure_def,
    Measure.integral_bind (f := fun x : ℝ ↦ x) (measurable_of_countable _).aemeasurable hint]
  simp_rw [Measure.integral_id_convolutionPower hν, nsmul_eq_mul]
  exact integral_mul_const _ _

private lemma memLp_id_two_compoundMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ρ : Measure ℕ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hρ : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (hν : MemLp (id : E → E) 2 ν) :
    MemLp (id : E → E) 2 (compoundMeasure ρ ν) := by
  rw [compoundMeasure_def]
  have hK : Measurable ν.convolutionPower := measurable_of_countable _
  rw [Measure.memLp_two_bind_iff hK aestronglyMeasurable_id]
  refine ⟨Eventually.of_forall (Measure.memLp_id_convolutionPower hν), ?_⟩
  have hρ_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) ρ := by
    have h := (memLp_two_iff_integrable_sq_norm
      (measurable_of_countable _).aestronglyMeasurable).mp hρ
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hν2 : MemLp (id : E → E) (ENNReal.ofReal 2) ν := by simpa using hν
  refine (hρ_sq.mul_const (∫ x : E, ‖x‖ ^ 2 ∂ν)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun n ↦ ?_)
  dsimp only [id_eq]
  have hnonneg : 0 ≤ ∫ x : E, ‖x‖ ^ 2 ∂ν.convolutionPower n :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnonneg]
  have hbound := Measure.integral_norm_rpow_convolutionPower_le (μ := ν) (p := 2) one_le_two hν2 n
  simpa only [Real.rpow_two] using hbound

private lemma memLp_two_prodMk_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ (U ω, V ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (U ω, V ω)) P :=
    hU.aestronglyMeasurable.prodMk hV.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hU_sq : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  refine (hU_sq.add hV_sq).mono' (hmeas.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), Prod.norm_mk]
  rcases le_total ‖U ω‖ ‖V ω‖ with hle | hle
  · rw [max_eq_right hle]; linarith [sq_nonneg ‖U ω‖]
  · rw [max_eq_left hle]; linarith [sq_nonneg ‖V ω‖]

private lemma covariance_fst_snd_compoundMeasure {ρ : Measure ℕ} {ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (hν : MemLp (id : ℝ × ℝ → ℝ × ℝ) 2 ν) :
    cov[Prod.fst, Prod.snd; compoundMeasure ρ ν] =
      (∫ n : ℕ, (n : ℝ) ∂ρ) * cov[Prod.fst, Prod.snd; ν] +
        (∫ z : ℝ × ℝ, z.1 ∂ν) * (∫ z : ℝ × ℝ, z.2 ∂ν) * Var[fun n : ℕ ↦ (n : ℝ); ρ] := by
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hK : Measurable ν.convolutionPower := measurable_of_countable _
  have hprob : ∀ᵐ n ∂ρ, IsProbabilityMeasure (ν.convolutionPower n) :=
    Eventually.of_forall fun _ ↦ inferInstance
  have h_id_bind : MemLp (id : ℝ × ℝ → ℝ × ℝ) 2 (ρ.bind ν.convolutionPower) := by
    rw [← compoundMeasure_def]
    exact memLp_id_two_compoundMeasure hρ hν
  have hL_bind : MemLp L 2 (ρ.bind ν.convolutionPower) :=
    by simpa [Function.comp_def] using L.comp_memLp' h_id_bind
  have hM_bind : MemLp M 2 (ρ.bind ν.convolutionPower) :=
    by simpa [Function.comp_def] using M.comp_memLp' h_id_bind
  have hL_ν : MemLp L 2 ν :=
    by simpa [Function.comp_def] using L.comp_memLp' hν
  have hM_ν : MemLp M 2 ν :=
    by simpa [Function.comp_def] using M.comp_memLp' hν
  have hbind := TauCeti.Probability.covariance_bind hK hprob hL_bind hM_bind
  change cov[L, M; compoundMeasure ρ ν] = _
  rw [compoundMeasure_def, hbind]
  have h1 : (∫ n : ℕ, covariance L M (ν.convolutionPower n) ∂ρ) =
      (∫ n : ℕ, (n : ℝ) ∂ρ) * cov[L, M; ν] := by
    simp_rw [Measure.covariance_convolutionPower ν L M hL_ν hM_ν]
    exact integral_mul_const _ _
  have h2 : covariance (fun n : ℕ ↦ ∫ x, L x ∂ν.convolutionPower n)
        (fun n : ℕ ↦ ∫ x, M x ∂ν.convolutionPower n) ρ =
      (∫ z : ℝ × ℝ, L z ∂ν) * (∫ z : ℝ × ℝ, M z ∂ν) * Var[fun n : ℕ ↦ (n : ℝ); ρ] := by
    simp_rw [Measure.integral_continuousLinearMap_convolutionPower ν L (hL_ν.integrable one_le_two),
      Measure.integral_continuousLinearMap_convolutionPower ν M (hM_ν.integrable one_le_two)]
    rw [covariance_mul_const_left, covariance_mul_const_right,
      covariance_self (measurable_of_countable _).aemeasurable]
    ring
  rw [h1, h2]
  rfl

private lemma covariance_equalCompoundSum_comp_pair {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {φ₁ φ₂ : (ι → ℕ) → ℝ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hφ₁_Lp : MemLp (fun ω ↦ φ₁ (Y 0 ω)) 2 P)
    (hφ₂_Lp : MemLp (fun ω ↦ φ₂ (Y 0 ω)) 2 P) :
    cov[equalCompoundSum N (fun m ω ↦ φ₁ (Y m ω)),
        equalCompoundSum N (fun m ω ↦ φ₂ (Y m ω)); P] =
      (∫ ω, (N ω : ℝ) ∂P) * cov[fun ω ↦ φ₁ (Y 0 ω), fun ω ↦ φ₂ (Y 0 ω); P] +
        (∫ ω, φ₁ (Y 0 ω) ∂P) * (∫ ω, φ₂ (Y 0 ω) ∂P) * Var[fun ω ↦ (N ω : ℝ); P] := by
  let ψ : (ι → ℕ) → ℝ × ℝ := fun v ↦ (φ₁ v, φ₂ v)
  have hψ : Measurable ψ := hφ₁.prodMk hφ₂
  have hY0 : AEMeasurable (Y 0) P := (hY_ident 0).aemeasurable_fst
  have hZ0_meas : AEMeasurable (fun ω ↦ ψ (Y 0 ω)) P := hψ.comp_aemeasurable hY0
  have hlaw := hasLaw_equalCompoundSum_comp hN hY_indep hY_ident hNY hψ
  let ρ : Measure ℕ := P.map N
  let ν : Measure (ℝ × ℝ) := P.map (fun ω ↦ ψ (Y 0 ω))
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hZ0_meas).mpr inferInstance
  have hρ_Lp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ :=
    (memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable hN).mpr hN_Lp
  have hν_Lp : MemLp (id : ℝ × ℝ → ℝ × ℝ) 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id hZ0_meas).mpr
      (memLp_two_prodMk_real hφ₁_Lp hφ₂_Lp)
  have hfst_sum : (fun ω ↦ (equalCompoundSum N (fun m ω ↦ ψ (Y m ω)) ω).1) =
      equalCompoundSum N (fun m ω ↦ φ₁ (Y m ω)) := by
    ext ω
    simp [ψ, equalCompoundSum_eq_sum_range, Prod.fst_sum]
  have hsnd_sum : (fun ω ↦ (equalCompoundSum N (fun m ω ↦ ψ (Y m ω)) ω).2) =
      equalCompoundSum N (fun m ω ↦ φ₂ (Y m ω)) := by
    ext ω
    simp [ψ, equalCompoundSum_eq_sum_range, Prod.snd_sum]
  have hcov_pull := hlaw.covariance_fun_comp (f := Prod.fst) (g := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  rw [← hfst_sum, ← hsnd_sum, hcov_pull, covariance_fst_snd_compoundMeasure hρ_Lp hν_Lp]
  have hEN : (∫ n : ℕ, (n : ℝ) ∂ρ) = ∫ ω, (N ω : ℝ) ∂P :=
    integral_map hN (measurable_of_countable _).aestronglyMeasurable
  have hVN : Var[fun n : ℕ ↦ (n : ℝ); ρ] = Var[fun ω ↦ (N ω : ℝ); P] :=
    variance_map (measurable_of_countable _).aemeasurable hN
  have hcov_ν : cov[Prod.fst, Prod.snd; ν] = cov[fun ω ↦ φ₁ (Y 0 ω), fun ω ↦ φ₂ (Y 0 ω); P] :=
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable hZ0_meas
  have hE1 : (∫ z : ℝ × ℝ, z.1 ∂ν) = ∫ ω, φ₁ (Y 0 ω) ∂P :=
    integral_map hZ0_meas measurable_fst.aestronglyMeasurable
  have hE2 : (∫ z : ℝ × ℝ, z.2 ∂ν) = ∫ ω, φ₂ (Y 0 ω) ∂P :=
    integral_map hZ0_meas measurable_snd.aestronglyMeasurable
  rw [hEN, hVN, hcov_ν, hE1, hE2]

private lemma map_cond_eq_map_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {U : Ω → ℝ}
    (hNU : IndepFun N U P) (hN : AEMeasurable N P) (hU : AEMeasurable U P)
    {n : ℕ} (hn : P {ω | N ω = n} ≠ 0) :
    (P[|N ← n]).map U = P.map U := by
  let N' : Ω → ℕ := hN.mk N
  let U' : Ω → ℝ := hU.mk U
  have hN_ae : N =ᵐ[P] N' := hN.ae_eq_mk
  have hU_ae : U =ᵐ[P] U' := hU.ae_eq_mk
  have hs_ae : (N ⁻¹' {n}) =ᵐ[P] (N' ⁻¹' {n}) :=
    hN_ae.mono fun ω hω ↦ by simp [hω]
  have hcond_eq : P[|N ← n] = P[|N' ← n] := cond_congr_ae hs_ae
  have hU_cond_ae : U =ᵐ[P[|N' ← n]] U' := cond_absolutelyContinuous hU_ae
  have hNU' : IndepFun N' U' P := hNU.congr hN_ae hU_ae
  have hs' : MeasurableSet (N' ⁻¹' {n}) := hN.measurable_mk (measurableSet_singleton n)
  have hn' : P (N' ⁻¹' {n}) ≠ 0 := by rwa [← measure_congr hs_ae]
  rw [hcond_eq, Measure.map_congr hU_cond_ae, Measure.map_congr hU_ae]
  ext B hB
  rw [Measure.map_apply hU.measurable_mk hB, Measure.map_apply hU.measurable_mk hB,
    cond_apply hs', hNU'.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hn' (measure_ne_top P _), one_mul]

private lemma integrable_and_integral_cond_summand_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}
    (hN : AEMeasurable N P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P) {n : ℕ}
    (hn : P {ω | N ω = n} ≠ 0) (m : ℕ) :
    Integrable (fun ω ↦ (Y m ω i : ℝ)) P[|N ← n] ∧
      (∫ ω, (Y m ω i : ℝ) ∂P[|N ← n]) = ∫ ω, (Y 0 ω i : ℝ) ∂P := by
  let πm : (ℕ → ι → ℕ) → ℝ := fun seq ↦ (seq m i : ℝ)
  have hπm : Measurable πm :=
    (measurable_from_nat (α := ℝ)).comp ((measurable_pi_apply i).comp (measurable_pi_apply m))
  have hNUm : IndepFun N (fun ω ↦ (Y m ω i : ℝ)) P := hNY.comp measurable_id hπm
  have hUm_id : IdentDistrib (fun ω ↦ (Y m ω i : ℝ)) (fun ω ↦ (Y 0 ω i : ℝ)) P P :=
    (hY_ident m).comp ((measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i))
  have hUm_int : Integrable (fun ω ↦ (Y m ω i : ℝ)) P := hUm_id.integrable_iff.mpr hYi_int
  have hUm_cond : AEMeasurable (fun ω ↦ (Y m ω i : ℝ)) P[|N ← n] :=
    hUm_id.aemeasurable_fst.mono_ac cond_absolutelyContinuous
  have hmap := map_cond_eq_map_of_indepFun hNUm hN hUm_id.aemeasurable_fst hn
  have hmap_int : Integrable (id : ℝ → ℝ) ((P[|N ← n]).map (fun ω ↦ (Y m ω i : ℝ))) := by
    rw [hmap]
    exact (integrable_map_measure aestronglyMeasurable_id hUm_id.aemeasurable_fst).mpr hUm_int
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hUm_cond).mp hmap_int, ?_⟩
  calc
    (∫ ω, (Y m ω i : ℝ) ∂P[|N ← n])
      = ∫ x : ℝ, x ∂(P[|N ← n]).map (fun ω ↦ (Y m ω i : ℝ)) :=
        (integral_map hUm_cond aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, x ∂P.map (fun ω ↦ (Y m ω i : ℝ)) := by rw [hmap]
    _ = ∫ ω, (Y m ω i : ℝ) ∂P := integral_map hUm_id.aemeasurable_fst aestronglyMeasurable_id
    _ = ∫ ω, (Y 0 ω i : ℝ) ∂P := hUm_id.integral_eq

end PrivateHelpers

/-! ### 2. Integrability, $L^2$ Preservation, and Wald Expectations -/

section Expectations

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

private lemma integrable_and_integral_equalCompoundSum_coord (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P) :
    Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P ∧
      (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P) =
        (∫ ω, (N ω : ℝ) ∂P) * ∫ ω, (Y 0 ω i : ℝ) ∂P := by
  have hY0i := aemeasurable_summand_coord (hY_ident 0).aemeasurable_fst i
  have hlaw := hasLaw_equalCompoundSum_coord_real hN hY_indep hY_ident hNY i
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ (Y 0 ω i : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hY0i).mpr inferInstance
  have hρ_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (P.map N) :=
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable hN).mpr hN_int
  have hν_int : Integrable (id : ℝ → ℝ) (P.map (fun ω ↦ (Y 0 ω i : ℝ))) :=
    (integrable_map_measure aestronglyMeasurable_id hY0i).mpr hYi_int
  have hint_comp := integrable_id_compoundMeasure_real hρ_int hν_int
  rw [← hlaw.map_eq] at hint_comp
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hlaw.aemeasurable).mp hint_comp, ?_⟩
  have hpull := hlaw.integral_comp (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  dsimp only [Function.comp_def] at hpull
  rw [hpull, integral_id_compoundMeasure_real hρ_int hν_int,
    integral_map hN (measurable_of_countable _).aestronglyMeasurable,
    integral_map (f := fun x : ℝ ↦ x) hY0i aestronglyMeasurable_id]

/-- **Coordinate integrability of a multivariate compound random sum**: if `N` and `Y 0 · i` are
integrable under `P`, then the `i`-th coordinate of `equalCompoundSum N Y` is integrable under
`P`. -/
theorem integrable_equalCompoundSum_coord (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i : ι} (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P) :
    Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P :=
  (integrable_and_integral_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_int hYi_int).1

/-- **Coordinate square-integrability of a multivariate compound random sum**: if `N` and `Y 0 · i`
belong to `L²(P)`, then the `i`-th coordinate of `equalCompoundSum N Y` belongs to `L²(P)`. -/
theorem memLp_two_equalCompoundSum_coord (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i : ι} (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P) :
    MemLp (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) 2 P := by
  have hY0i := aemeasurable_summand_coord (hY_ident 0).aemeasurable_fst i
  have hlaw := hasLaw_equalCompoundSum_coord_real hN hY_indep hY_ident hNY i
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have : IsProbabilityMeasure (P.map (fun ω ↦ (Y 0 ω i : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hY0i).mpr inferInstance
  have hρ_Lp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (P.map N) :=
    (memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable hN).mpr hN_Lp
  have hν_Lp : MemLp (id : ℝ → ℝ) 2 (P.map (fun ω ↦ (Y 0 ω i : ℝ))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY0i).mpr hYi_Lp
  have hLp_comp := memLp_id_two_compoundMeasure hρ_Lp hν_Lp
  rw [← hlaw.map_eq] at hLp_comp
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hLp_comp

/-- **Wald's first identity for multivariate compound random sums**: when `N` and `Y 0 · i` are
integrable under `P`, the expectation of `(equalCompoundSum N Y · i : ℝ)` equals
`(∫ ω, (N ω : ℝ) ∂P) * ∫ ω, (Y 0 ω i : ℝ) ∂P`. -/
theorem integral_equalCompoundSum_coord (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i : ι} (hN_int : Integrable (fun ω ↦ (N ω : ℝ)) P)
    (hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P) :
    ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P =
      (∫ ω, (N ω : ℝ) ∂P) * ∫ ω, (Y 0 ω i : ℝ) ∂P :=
  (integrable_and_integral_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_int hYi_int).2

/-- Conditional integrability of `(equalCompoundSum N Y · i : ℝ)` under `P[|N ← n]` whenever
`Y 0 · i` is integrable under `P` (with no moment condition on `N`). -/
theorem integrable_cond_equalCompoundSum_coord_given_count (hN : AEMeasurable N P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P) (n : ℕ) :
    Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P[|N ← n] := by
  by_cases hn : P {ω | N ω = n} = 0
  · have hzero : P[|N ← n] = 0 := cond_eq_zero_of_meas_eq_zero hn
    rw [hzero]
    exact integrable_zero_measure
  · have hnull : NullMeasurableSet (N ⁻¹' {n}) P :=
      hN.nullMeasurable (measurableSet_singleton n)
    have hae : (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) =ᵐ[P[|N ← n]]
        fun ω ↦ ∑ m ∈ Finset.range n, (Y m ω i : ℝ) := by
      filter_upwards [ae_cond_mem₀ hnull] with ω hω
      change N ω = n at hω
      simp [equalCompoundSum_apply, hω]
    exact (integrable_finsetSum (Finset.range n) fun m _ ↦
      (integrable_and_integral_cond_summand_coord hN hY_ident hNY hYi_int hn m).1).congr hae.symm

/-- **Conditional expectation of a compound coordinate given the summand count**: if `Y 0 · i` is
integrable under `P` and `P {ω | N ω = n} ≠ 0`, then
`∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|N ← n] = (n : ℝ) * ∫ ω, (Y 0 ω i : ℝ) ∂P` without any
integrability assumption on `N`. -/
theorem cond_integral_equalCompoundSum_coord_given_count (hN : AEMeasurable N P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hYi_int : Integrable (fun ω ↦ (Y 0 ω i : ℝ)) P) {n : ℕ}
    (hn : P {ω | N ω = n} ≠ 0) :
    ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|N ← n] =
      (n : ℝ) * ∫ ω, (Y 0 ω i : ℝ) ∂P := by
  have hnull : NullMeasurableSet (N ⁻¹' {n}) P :=
    hN.nullMeasurable (measurableSet_singleton n)
  have hae : (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) =ᵐ[P[|N ← n]]
      fun ω ↦ ∑ m ∈ Finset.range n, (Y m ω i : ℝ) := by
    filter_upwards [ae_cond_mem₀ hnull] with ω hω
    change N ω = n at hω
    simp [equalCompoundSum_apply, hω]
  have hterm := fun m ↦ integrable_and_integral_cond_summand_coord hN hY_ident hNY hYi_int hn m
  rw [integral_congr_ae hae, integral_finsetSum (Finset.range n) fun m _ ↦ (hterm m).1]
  rw [Finset.sum_congr rfl fun m _ ↦ (hterm m).2,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Expectations

/-! ### 3. Marginal Variance, Fisher Dispersion Index, and Correlation with the Count -/

section MarginalSecondMoments

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

/-- **Wald's variance decomposition for a compound coordinate**: when `N` and `Y 0 · i` belong to
`L²(P)`, the variance of `(equalCompoundSum N Y · i : ℝ)` equals
`Var[N; P] * (∫ Y 0 · i ∂P) ^ 2 + (∫ N ∂P) * Var[Y 0 · i; P]`. -/
theorem variance_equalCompoundSum_coord (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i : ι} (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P) :
    Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P] =
      Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 +
        (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω i : ℝ); P] := by
  let φ : (ι → ℕ) → ℝ := fun v ↦ (v i : ℝ)
  have hφ : Measurable φ := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hX_Lp := memLp_two_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp
  have heq : (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) =
      equalCompoundSum N (fun m ω ↦ φ (Y m ω)) := by
    ext ω
    simp [φ, equalCompoundSum_apply]
  have hcov := covariance_equalCompoundSum_comp_pair hN hY_indep hY_ident hNY
    hφ hφ hN_Lp hYi_Lp hYi_Lp
  rw [← covariance_self hX_Lp.aemeasurable, heq, hcov,
    covariance_self hYi_Lp.aemeasurable]
  dsimp only [φ]
  ring

/-- Positivity of `Var[equalCompoundSum N Y · i; P]` when `0 < Var[N; P]` and
`0 < ∫ ω, (Y 0 ω i : ℝ) ∂P`. -/
theorem variance_equalCompoundSum_coord_pos_of_count (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hVN : 0 < Var[fun ω ↦ (N ω : ℝ); P]) (hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P) :
    0 < Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P] := by
  rw [variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp]
  have hEN : 0 ≤ ∫ ω, (N ω : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hVYi : 0 ≤ Var[fun ω ↦ (Y 0 ω i : ℝ); P] := variance_nonneg _ P
  exact add_pos_of_pos_of_nonneg (mul_pos hVN (sq_pos_of_pos hEYi)) (mul_nonneg hEN hVYi)

/-- Positivity of `Var[equalCompoundSum N Y · i; P]` when `0 < ∫ ω, (N ω : ℝ) ∂P` and
`0 < Var[Y 0 · i; P]`. -/
theorem variance_equalCompoundSum_coord_pos_of_summand (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P) (hVYi : 0 < Var[fun ω ↦ (Y 0 ω i : ℝ); P]) :
    0 < Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P] := by
  rw [variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp]
  have hVN : 0 ≤ Var[fun ω ↦ (N ω : ℝ); P] := variance_nonneg _ P
  exact add_pos_of_nonneg_of_pos (mul_nonneg hVN (sq_nonneg _)) (mul_pos hEN hVYi)

/-- **Fisher index decomposition for a compound coordinate**: when `N` and `Y 0 · i` belong to
`L²(P)` with strictly positive expectations, the Fisher dispersion index of
`(equalCompoundSum N Y · i : ℝ)` equals
`fisherIndex N P * (∫ ω, (Y 0 ω i : ℝ) ∂P) + fisherIndex (Y 0 · i) P`. -/
theorem fisherIndex_equalCompoundSum_coord (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i : ι} (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P) (hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P) :
    fisherIndex (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P =
      fisherIndex (fun ω ↦ (N ω : ℝ)) P * (∫ ω, (Y 0 ω i : ℝ) ∂P) +
        fisherIndex (fun ω ↦ (Y 0 ω i : ℝ)) P := by
  rw [fisherIndex_def, fisherIndex_def, fisherIndex_def,
    variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp,
    integral_equalCompoundSum_coord hN hY_indep hY_ident hNY
      (hN_Lp.integrable one_le_two) (hYi_Lp.integrable one_le_two)]
  have hEN_ne : ∫ ω, (N ω : ℝ) ∂P ≠ 0 := hEN.ne'
  have hEYi_ne : ∫ ω, (Y 0 ω i : ℝ) ∂P ≠ 0 := hEYi.ne'
  field_simp [hEN_ne, hEYi_ne]

/-- **Covariance between a compound coordinate and the summand count**: when `N` and `Y 0 · i`
belong to `L²(P)`, `cov[equalCompoundSum N Y · i, N; P] = (∫ Y 0 · i ∂P) * Var[N; P]`. -/
theorem covariance_equalCompoundSum_coord_count (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P) :
    cov[fun ω ↦ (equalCompoundSum N Y ω i : ℝ), fun ω ↦ (N ω : ℝ); P] =
      (∫ ω, (Y 0 ω i : ℝ) ∂P) * Var[fun ω ↦ (N ω : ℝ); P] := by
  let φ₁ : (ι → ℕ) → ℝ := fun v ↦ (v i : ℝ)
  let φ₂ : (ι → ℕ) → ℝ := fun _ ↦ 1
  have hφ₁ : Measurable φ₁ := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hφ₂ : Measurable φ₂ := measurable_const
  have hsum1 : equalCompoundSum N (fun m ω ↦ φ₁ (Y m ω)) =
      fun ω ↦ (equalCompoundSum N Y ω i : ℝ) := by
    ext ω
    simp [φ₁, equalCompoundSum_apply]
  have hsum2 : equalCompoundSum N (fun m ω ↦ φ₂ (Y m ω)) = fun ω ↦ (N ω : ℝ) := by
    ext ω
    simp [φ₂, equalCompoundSum_eq_sum_range]
  have hcov := covariance_equalCompoundSum_comp_pair hN hY_indep hY_ident hNY
    hφ₁ hφ₂ hN_Lp hYi_Lp (memLp_const 1)
  rw [hsum1, hsum2] at hcov
  rw [hcov]
  dsimp only [φ₁, φ₂]
  simp [covariance_const_right]

/-- **Moment formula for the Pearson correlation between a compound coordinate and `N`**: when `N`
and `Y 0 · i` belong to `L²(P)` with `0 < Var[N; P]` and `0 < ∫ ω, (Y 0 ω i : ℝ) ∂P`,
`pearsonCorr X_{i,N} N P` equals
`(∫ Y 0 · i ∂P) * √(Var[N; P] / (Var[N; P] * (∫ Y 0 · i ∂P) ^ 2 + (∫ N ∂P) * Var[Y 0 · i; P]))`. -/
theorem pearsonCorr_equalCompoundSum_coord_count (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hVN : 0 < Var[fun ω ↦ (N ω : ℝ); P]) (hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) (fun ω ↦ (N ω : ℝ)) P =
      (∫ ω, (Y 0 ω i : ℝ) ∂P) *
        Real.sqrt (Var[fun ω ↦ (N ω : ℝ); P] /
          (Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 +
            (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω i : ℝ); P])) := by
  have hD_pos := variance_equalCompoundSum_coord_pos_of_count hN hY_indep hY_ident hNY
    hN_Lp hYi_Lp hVN hEYi
  rw [variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp] at hD_pos
  rw [pearsonCorr_def,
    covariance_equalCompoundSum_coord_count hN hY_indep hY_ident hNY hN_Lp hYi_Lp,
    variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp,
    Real.sqrt_div hVN.le]
  set D := Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 +
    (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω i : ℝ); P]
  set VN := Var[fun ω ↦ (N ω : ℝ); P]
  have hsN_ne : Real.sqrt VN ≠ 0 := (Real.sqrt_pos.mpr hVN).ne'
  have hsD_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  rw [mul_div_assoc]
  congr 1
  rw [div_eq_div_iff (mul_ne_zero hsD_ne hsN_ne) hsD_ne]
  calc
    VN * Real.sqrt D = (Real.sqrt VN * Real.sqrt VN) * Real.sqrt D := by
      rw [Real.mul_self_sqrt hVN.le]
    _ = Real.sqrt VN * (Real.sqrt D * Real.sqrt VN) := by ring

/-- **Dispersion-index formula for the Pearson correlation between a compound coordinate and `N`**:
under the hypotheses of `pearsonCorr_equalCompoundSum_coord_count`,
`pearsonCorr X_{i,N} N P = √(fisherIndex N P / (fisherIndex N P + coeffVar (Y 0 · i) P ^ 2))`. -/
theorem pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hVN : 0 < Var[fun ω ↦ (N ω : ℝ); P]) (hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) (fun ω ↦ (N ω : ℝ)) P =
      Real.sqrt (fisherIndex (fun ω ↦ (N ω : ℝ)) P /
        (fisherIndex (fun ω ↦ (N ω : ℝ)) P +
          coeffVar (fun ω ↦ (Y 0 ω i : ℝ)) P ^ 2)) := by
  have hEN : 0 < ∫ ω, (N ω : ℝ) ∂P := integral_natCast_pos_of_variance_pos hN_Lp hVN
  rw [pearsonCorr_equalCompoundSum_coord_count hN hY_indep hY_ident hNY hN_Lp hYi_Lp hVN hEYi,
    fisherIndex_def, coeffVar_sq]
  set EY := ∫ ω, (Y 0 ω i : ℝ) ∂P
  set EN := ∫ ω, (N ω : ℝ) ∂P
  set VN := Var[fun ω ↦ (N ω : ℝ); P]
  set VY := Var[fun ω ↦ (Y 0 ω i : ℝ); P]
  have hVYi_nonneg : 0 ≤ VY := variance_nonneg _ P
  have hD_pos : 0 < VN * EY ^ 2 + EN * VY :=
    add_pos_of_pos_of_nonneg (mul_pos hVN (sq_pos_of_pos hEYi)) (mul_nonneg hEN.le hVYi_nonneg)
  have hEY_sqrt : EY = Real.sqrt (EY ^ 2) := (Real.sqrt_sq hEYi.le).symm
  nth_rw 1 [hEY_sqrt]
  rw [← Real.sqrt_mul (sq_nonneg EY)]
  congr 1
  have hEN_ne : EN ≠ 0 := hEN.ne'
  have hEY_ne : EY ≠ 0 := hEYi.ne'
  have hD_ne : VN * EY ^ 2 + EN * VY ≠ 0 := hD_pos.ne'
  have hden2_pos : 0 < VN / EN + VY / EY ^ 2 :=
    add_pos_of_pos_of_nonneg (div_pos hVN hEN) (div_nonneg hVYi_nonneg (sq_nonneg EY))
  have hden2_ne : VN / EN + VY / EY ^ 2 ≠ 0 := hden2_pos.ne'
  field_simp [hEN_ne, hEY_ne, hD_ne, hden2_ne]

end MarginalSecondMoments

/-! ### 4. Pairwise Coordinate Covariance, Repaired Correlation, and Counterexamples -/

section PairwiseMoments

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

/-- **Bivariate compound covariance identity**: when `N`, `Y 0 · i`, and `Y 0 · j` belong to
`L²(P)`, the covariance between coordinates `i` and `j` of `equalCompoundSum N Y` equals
`(∫ N ∂P) * cov[Y 0 · i, Y 0 · j; P] + (∫ Y 0 · i ∂P) * (∫ Y 0 · j ∂P) * Var[N; P]`. -/
theorem covariance_equalCompoundSum_coords (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hYj_Lp : MemLp (fun ω ↦ (Y 0 ω j : ℝ)) 2 P) :
    cov[fun ω ↦ (equalCompoundSum N Y ω i : ℝ),
        fun ω ↦ (equalCompoundSum N Y ω j : ℝ); P] =
      (∫ ω, (N ω : ℝ) ∂P) *
          cov[fun ω ↦ (Y 0 ω i : ℝ), fun ω ↦ (Y 0 ω j : ℝ); P] +
        (∫ ω, (Y 0 ω i : ℝ) ∂P) * (∫ ω, (Y 0 ω j : ℝ) ∂P) *
          Var[fun ω ↦ (N ω : ℝ); P] := by
  let φ₁ : (ι → ℕ) → ℝ := fun v ↦ (v i : ℝ)
  let φ₂ : (ι → ℕ) → ℝ := fun v ↦ (v j : ℝ)
  have hφ₁ : Measurable φ₁ := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hφ₂ : Measurable φ₂ := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply j)
  have hsum1 : equalCompoundSum N (fun m ω ↦ φ₁ (Y m ω)) =
      fun ω ↦ (equalCompoundSum N Y ω i : ℝ) := by
    ext ω
    simp [φ₁, equalCompoundSum_apply]
  have hsum2 : equalCompoundSum N (fun m ω ↦ φ₂ (Y m ω)) =
      fun ω ↦ (equalCompoundSum N Y ω j : ℝ) := by
    ext ω
    simp [φ₂, equalCompoundSum_apply]
  have hcov := covariance_equalCompoundSum_comp_pair hN hY_indep hY_ident hNY
    hφ₁ hφ₂ hN_Lp hYi_Lp hYj_Lp
  rwa [hsum1, hsum2] at hcov

/-- **Repaired moment formula for the Pearson correlation between two compound coordinates**: when
`N`, `Y 0 · i`, and `Y 0 · j` belong to `L²(P)`, `pearsonCorr X_{i,N} X_{j,N} P` equals
`((∫ N ∂P) * cov[Y 0 · i, Y 0 · j; P] + (∫ Y 0 · i ∂P) * (∫ Y 0 · j ∂P) * Var[N; P])` divided by
`√((Var[N; P] * (∫ Y 0 · i ∂P) ^ 2 + (∫ N ∂P) * Var[Y 0 · i; P]) *
   (Var[N; P] * (∫ Y 0 · j ∂P) ^ 2 + (∫ N ∂P) * Var[Y 0 · j; P]))`. -/
theorem pearsonCorr_equalCompoundSum_coords (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hYj_Lp : MemLp (fun ω ↦ (Y 0 ω j : ℝ)) 2 P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P =
      ((∫ ω, (N ω : ℝ) ∂P) *
          cov[fun ω ↦ (Y 0 ω i : ℝ), fun ω ↦ (Y 0 ω j : ℝ); P] +
        (∫ ω, (Y 0 ω i : ℝ) ∂P) * (∫ ω, (Y 0 ω j : ℝ) ∂P) *
          Var[fun ω ↦ (N ω : ℝ); P]) /
        Real.sqrt
          ((Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 +
              (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω i : ℝ); P]) *
            (Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω j : ℝ) ∂P) ^ 2 +
              (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω j : ℝ); P])) := by
  rw [pearsonCorr_def,
    covariance_equalCompoundSum_coords hN hY_indep hY_ident hNY hN_Lp hYi_Lp hYj_Lp,
    ← Real.sqrt_mul (variance_nonneg _ P),
    variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp,
    variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYj_Lp]

/-- Positivity of `coeffVar (Y 0 · i) P ^ 2 + fisherIndex N P` whenever `N` and `Y 0 · i` have
strictly positive expectations and `equalCompoundSum N Y · i` has strictly positive variance. -/
theorem coeffVar_sq_add_fisherIndex_pos (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P) (hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P)
    (hVXi : 0 < Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P]) :
    0 < coeffVar (fun ω ↦ (Y 0 ω i : ℝ)) P ^ 2 + fisherIndex (fun ω ↦ (N ω : ℝ)) P := by
  have h1 := hVXi
  rw [variance_equalCompoundSum_coord hN hY_indep hY_ident hNY hN_Lp hYi_Lp] at h1
  rw [coeffVar_sq, fisherIndex_def]
  have hfac : Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 +
      (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω i : ℝ); P] =
    (∫ ω, (N ω : ℝ) ∂P) * (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 *
      (Var[fun ω ↦ (Y 0 ω i : ℝ); P] / (∫ ω, (Y 0 ω i : ℝ) ∂P) ^ 2 +
        Var[fun ω ↦ (N ω : ℝ); P] / ∫ ω, (N ω : ℝ) ∂P) := by
    have hEN_ne : ∫ ω, (N ω : ℝ) ∂P ≠ 0 := hEN.ne'
    have hEYi_ne : ∫ ω, (Y 0 ω i : ℝ) ∂P ≠ 0 := hEYi.ne'
    field_simp [hEN_ne, hEYi_ne]
    ring
  rw [hfac] at h1
  exact pos_of_mul_pos_right h1 (mul_nonneg hEN.le (sq_nonneg _))

/-- **Repaired joint-variation formula for the Pearson correlation between two compound
coordinates**: when `N`, `Y 0 · i`, and `Y 0 · j` belong to `L²(P)` with strictly positive
expectations and `0 ≤ cov[Y 0 · i, Y 0 · j; P]`, `pearsonCorr X_{i,N} X_{j,N} P` equals
`(jointCoeffVar (Y 0 · i) (Y 0 · j) P ^ 2 + fisherIndex N P)` divided by
`√((coeffVar (Y 0 · i) P ^ 2 + fisherIndex N P) * (coeffVar (Y 0 · j) P ^ 2 + fisherIndex N P))`
(with strictly positive denominator factors whenever `0 < Var[X_{i,N}; P]` and
`0 < Var[X_{j,N}; P]`, see `coeffVar_sq_add_fisherIndex_pos`). -/
theorem pearsonCorr_equalCompoundSum_coords_eq_jointCoeffVar (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι}
    (hN_Lp : MemLp (fun ω ↦ (N ω : ℝ)) 2 P)
    (hYi_Lp : MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P)
    (hYj_Lp : MemLp (fun ω ↦ (Y 0 ω j : ℝ)) 2 P)
    (hcov : 0 ≤ cov[fun ω ↦ (Y 0 ω i : ℝ), fun ω ↦ (Y 0 ω j : ℝ); P])
    (hEN : 0 < ∫ ω, (N ω : ℝ) ∂P)
    (hEYi : 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P)
    (hEYj : 0 < ∫ ω, (Y 0 ω j : ℝ) ∂P) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω j : ℝ)) P =
      (jointCoeffVar (fun ω ↦ (Y 0 ω i : ℝ)) (fun ω ↦ (Y 0 ω j : ℝ)) P ^ 2 +
          fisherIndex (fun ω ↦ (N ω : ℝ)) P) /
        Real.sqrt
          ((coeffVar (fun ω ↦ (Y 0 ω i : ℝ)) P ^ 2 + fisherIndex (fun ω ↦ (N ω : ℝ)) P) *
            (coeffVar (fun ω ↦ (Y 0 ω j : ℝ)) P ^ 2 + fisherIndex (fun ω ↦ (N ω : ℝ)) P)) := by
  rw [pearsonCorr_equalCompoundSum_coords hN hY_indep hY_ident hNY hN_Lp hYi_Lp hYj_Lp,
    jointCoeffVar_sq hcov hEYi hEYj, coeffVar_sq, coeffVar_sq, fisherIndex_def]
  set EN := ∫ ω, (N ω : ℝ) ∂P
  set EYi := ∫ ω, (Y 0 ω i : ℝ) ∂P
  set EYj := ∫ ω, (Y 0 ω j : ℝ) ∂P
  set VN := Var[fun ω ↦ (N ω : ℝ); P]
  set VYi := Var[fun ω ↦ (Y 0 ω i : ℝ); P]
  set VYj := Var[fun ω ↦ (Y 0 ω j : ℝ); P]
  set CY := cov[fun ω ↦ (Y 0 ω i : ℝ), fun ω ↦ (Y 0 ω j : ℝ); P]
  have hVi_eq : VN * EYi ^ 2 + EN * VYi = EN * EYi ^ 2 * (VYi / EYi ^ 2 + VN / EN) := by
    have hEN_ne : EN ≠ 0 := hEN.ne'
    have hEYi_ne : EYi ≠ 0 := hEYi.ne'
    field_simp [hEN_ne, hEYi_ne]
    ring
  have hVj_eq : VN * EYj ^ 2 + EN * VYj = EN * EYj ^ 2 * (VYj / EYj ^ 2 + VN / EN) := by
    have hEN_ne : EN ≠ 0 := hEN.ne'
    have hEYj_ne : EYj ≠ 0 := hEYj.ne'
    field_simp [hEN_ne, hEYj_ne]
    ring
  have hnum_eq : EN * CY + EYi * EYj * VN = EN * EYi * EYj * (CY / (EYi * EYj) + VN / EN) := by
    have hEN_ne : EN ≠ 0 := hEN.ne'
    have hEYi_ne : EYi ≠ 0 := hEYi.ne'
    have hEYj_ne : EYj ≠ 0 := hEYj.ne'
    field_simp [hEN_ne, hEYi_ne, hEYj_ne]
  have hprod_eq : (VN * EYi ^ 2 + EN * VYi) * (VN * EYj ^ 2 + EN * VYj) =
      (EN * EYi * EYj) ^ 2 * ((VYi / EYi ^ 2 + VN / EN) * (VYj / EYj ^ 2 + VN / EN)) := by
    rw [hVi_eq, hVj_eq]
    ring
  have hscale_pos : 0 < EN * EYi * EYj := mul_pos (mul_pos hEN hEYi) hEYj
  rw [hnum_eq, hprod_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hscale_pos.le,
    mul_div_mul_left _ _ hscale_pos.ne']

end PairwiseMoments

/-! ### 5. Concrete Binomial–Multinomial Counterexamples for Eq. (18) and Note 2 -/

section Counterexamples

private abbrev ceCarrier : Type := ℕ × (ℕ → Fin 2 → ℕ)
private def ceHalfUnit : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private def ceSimplex : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg _ := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    ext; push_cast; norm_num

private abbrev ceCountLaw : Measure ℕ := binomial 2 ceHalfUnit
private abbrev ceSummandLaw : Measure (Fin 2 → ℕ) :=
  TauCeti.Probability.multinomialMeasure 1 ceSimplex

private instance ceIsProbSummand : IsProbabilityMeasure ceSummandLaw :=
  TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 ceSimplex

private abbrev ceProb : Measure ceCarrier :=
  ceCountLaw.prod (Measure.infinitePi fun _ : ℕ ↦ ceSummandLaw)

private abbrev ceN : ceCarrier → ℕ := Prod.fst
private abbrev ceY (m : ℕ) (ω : ceCarrier) : Fin 2 → ℕ := ω.2 m

private lemma ce_measurable_N : Measurable ceN := measurable_fst
private lemma ce_measurable_Y (m : ℕ) : Measurable (ceY m) :=
  (measurable_pi_apply m).comp measurable_snd

private lemma ce_indep_NY : IndepFun ceN (fun ω m ↦ ceY m ω) ceProb :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private lemma ce_iIndep_Y : iIndepFun ceY ceProb := by
  have hindep_pi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ceSummandLaw)
    (X := fun _ ↦ (id : (Fin 2 → ℕ) → (Fin 2 → ℕ))) (fun _ ↦ measurable_id)
  have hmp : MeasurePreserving Prod.snd ceProb (Measure.infinitePi fun _ : ℕ ↦ ceSummandLaw) :=
    MeasureTheory.measurePreserving_snd
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep_pi ⊢
  intro S sets hsets
  have hinter : (⋂ i ∈ S, ceY i ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ S, (fun x : ℕ → Fin 2 → ℕ ↦ x i) ⁻¹' sets i) := by ext ω; simp [ceY]
  have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → Fin 2 → ℕ ↦ x i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
  have hpi_eq := hindep_pi S hsets
  dsimp only [id_eq] at hpi_eq
  rw [hinter, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hpi_eq]
  exact Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm

private lemma ce_hasLaw_Y (m : ℕ) : HasLaw (ceY m) ceSummandLaw ceProb :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ceSummandLaw) m).comp
    MeasureTheory.measurePreserving_snd).hasLaw

private lemma ce_ident_Y (m : ℕ) : IdentDistrib (ceY m) (ceY 0) ceProb ceProb :=
  (ce_hasLaw_Y m).identDistrib (ce_hasLaw_Y 0)

private lemma ce_hasLaw_N_real :
    HasLaw (fun ω : ceCarrier ↦ (ceN ω : ℝ)) Bin(ℝ, 2, ceHalfUnit) ceProb :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 2, ceHalfUnit) ceCountLaw).fun_comp
    MeasureTheory.measurePreserving_fst.hasLaw

private lemma ce_memLp_N : MemLp (fun ω : ceCarrier ↦ (ceN ω : ℝ)) 2 ceProb := by
  have hmem_bin : MemLp (id : ℝ → ℝ) 2 Bin(ℝ, 2, ceHalfUnit) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_map_cast_binomial _)
  rw [← ce_hasLaw_N_real.map_eq] at hmem_bin
  exact (memLp_map_measure_iff aestronglyMeasurable_id ce_hasLaw_N_real.aemeasurable).mp hmem_bin

private lemma ce_integral_N : ∫ ω : ceCarrier, (ceN ω : ℝ) ∂ceProb = 1 := by
  rw [integral_of_hasLaw_binomial ce_hasLaw_N_real]; simp [ceHalfUnit]

private lemma ce_variance_N : Var[fun ω : ceCarrier ↦ (ceN ω : ℝ); ceProb] = 1 / 2 := by
  rw [TauCeti.Probability.variance_of_hasLaw_binomial ce_hasLaw_N_real]; simp [ceHalfUnit]; norm_num

private lemma ce_fisherIndex_N : fisherIndex (fun ω : ceCarrier ↦ (ceN ω : ℝ)) ceProb = 1 / 2 := by
  rw [fisherIndex_def, ce_variance_N, ce_integral_N]; norm_num

private lemma ce_memLp_Y0 (i : Fin 2) : MemLp (fun ω : ceCarrier ↦ (ceY 0 ω i : ℝ)) 2 ceProb := by
  let g : (Fin 2 → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  have hg : Measurable g := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hν : MemLp g 2 ceSummandLaw := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    exact TauCeti.Probability.integrable_multinomialMeasure _ 1 ceSimplex
  have hlaw := ce_hasLaw_Y 0
  rw [← hlaw.map_eq] at hν
  exact (memLp_map_measure_iff hg.aestronglyMeasurable hlaw.aemeasurable).mp hν

private lemma ce_integral_Y0 (i : Fin 2) :
    ∫ ω : ceCarrier, (ceY 0 ω i : ℝ) ∂ceProb = 1 / 2 := by
  let g : (Fin 2 → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  have hg : Measurable g := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hpull := (ce_hasLaw_Y 0).integral_comp (f := g) hg.aestronglyMeasurable
  dsimp only [Function.comp_def, g] at hpull
  rw [hpull, TauCeti.Probability.integral_cast_apply_multinomialMeasure]
  simp [ceSimplex]

private lemma ce_covariance_Y0 (i j : Fin 2) :
    cov[fun ω : ceCarrier ↦ (ceY 0 ω i : ℝ), fun ω ↦ (ceY 0 ω j : ℝ); ceProb] =
      (if i = j then (1 / 2 : ℝ) else 0) - 1 / 4 := by
  let gi : (Fin 2 → ℕ) → ℝ := fun k ↦ (k i : ℝ)
  let gj : (Fin 2 → ℕ) → ℝ := fun k ↦ (k j : ℝ)
  have hmi : Measurable gi := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply i)
  have hmj : Measurable gj := (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply j)
  have hpull := (ce_hasLaw_Y 0).covariance_fun_comp (f := gi) (g := gj)
    hmi.aemeasurable hmj.aemeasurable
  dsimp only [Function.comp_def, gi, gj] at hpull
  rw [hpull, TauCeti.Probability.covariance_cast_apply_multinomialMeasure]
  have hw : ∀ k : Fin 2, (ceSimplex.weights k : ℝ) = 1 / 2 := fun k ↦ by simp [ceSimplex]
  rw [hw i, hw j]; split_ifs <;> norm_num

private lemma ce_variance_Y0 (i : Fin 2) :
    Var[fun ω : ceCarrier ↦ (ceY 0 ω i : ℝ); ceProb] = 1 / 4 := by
  rw [← covariance_self (ce_memLp_Y0 i).aemeasurable, ce_covariance_Y0]; simp; norm_num

private lemma ce_coeffVar_sq_Y0 (i : Fin 2) :
    coeffVar (fun ω : ceCarrier ↦ (ceY 0 ω i : ℝ)) ceProb ^ 2 = 1 := by
  rw [coeffVar_sq, ce_variance_Y0, ce_integral_Y0]; norm_num

private lemma ce_variance_X (i : Fin 2) :
    Var[fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω i : ℝ); ceProb] = 3 / 8 := by
  rw [variance_equalCompoundSum_coord ce_measurable_N.aemeasurable ce_iIndep_Y ce_ident_Y
      ce_indep_NY ce_memLp_N (ce_memLp_Y0 i),
    ce_variance_N, ce_integral_Y0, ce_integral_N, ce_variance_Y0]
  norm_num

private lemma ce_pearsonCorr_X :
    pearsonCorr (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 0 : ℝ))
      (fun ω : ceCarrier ↦ (equalCompoundSum ceN ceY ω 1 : ℝ)) ceProb = -1 / 3 := by
  rw [pearsonCorr_equalCompoundSum_coords ce_measurable_N.aemeasurable ce_iIndep_Y ce_ident_Y
      ce_indep_NY ce_memLp_N (ce_memLp_Y0 0) (ce_memLp_Y0 1),
    ce_integral_N, ce_covariance_Y0 0 1, ce_integral_Y0 0, ce_integral_Y0 1,
    ce_variance_N, ce_variance_Y0 0, ce_variance_Y0 1]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp only [hne, ↓reduceIte]
  have hrad : ((1 / 2 : ℝ) * (1 / 2) ^ 2 + 1 * (1 / 4)) *
      ((1 / 2) * (1 / 2) ^ 2 + 1 * (1 / 4)) = (3 / 8 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]; norm_num

private lemma ce_printed_first_rhs_eq :
    ((∫ ω : ceCarrier, (ceN ω : ℝ) ∂ceProb) *
        cov[fun ω : ceCarrier ↦ (ceY 0 ω 0 : ℝ), fun ω ↦ (ceY 1 ω 0 : ℝ); ceProb] +
      (∫ ω : ceCarrier, (ceY 0 ω 0 : ℝ) ∂ceProb) *
        (∫ ω : ceCarrier, (ceY 0 ω 1 : ℝ) ∂ceProb) *
        Var[fun ω : ceCarrier ↦ (ceN ω : ℝ); ceProb]) /
      Real.sqrt
        ((Var[fun ω : ceCarrier ↦ (ceN ω : ℝ); ceProb] *
            (∫ ω : ceCarrier, (ceY 0 ω 0 : ℝ) ∂ceProb) ^ 2 +
          (∫ ω : ceCarrier, (ceN ω : ℝ) ∂ceProb) *
            Var[fun ω : ceCarrier ↦ (ceY 0 ω 0 : ℝ); ceProb]) *
          (Var[fun ω : ceCarrier ↦ (ceN ω : ℝ); ceProb] *
            (∫ ω : ceCarrier, (ceY 0 ω 1 : ℝ) ∂ceProb) ^ 2 +
          (∫ ω : ceCarrier, (ceN ω : ℝ) ∂ceProb) *
            Var[fun ω : ceCarrier ↦ (ceY 0 ω 1 : ℝ); ceProb])) = 1 / 3 := by
  have hm0 : Measurable (fun v : Fin 2 → ℕ ↦ (v 0 : ℝ)) :=
    (measurable_from_nat (α := ℝ)).comp (measurable_pi_apply 0)
  have hind01 : IndepFun (fun ω : ceCarrier ↦ (ceY 0 ω 0 : ℝ))
      (fun ω : ceCarrier ↦ (ceY 1 ω 0 : ℝ)) ceProb :=
    (ce_iIndep_Y.indepFun (by decide : (0 : ℕ) ≠ 1)).comp hm0 hm0
  have hY1_Lp : MemLp (fun ω : ceCarrier ↦ (ceY 1 ω 0 : ℝ)) 2 ceProb :=
    ((ce_ident_Y 1).comp hm0).memLp_iff.mpr (ce_memLp_Y0 0)
  have hcov01 : cov[fun ω : ceCarrier ↦ (ceY 0 ω 0 : ℝ),
      fun ω ↦ (ceY 1 ω 0 : ℝ); ceProb] = 0 :=
    hind01.covariance_eq_zero (ce_memLp_Y0 0) hY1_Lp
  rw [hcov01, ce_integral_N, ce_integral_Y0 0, ce_integral_Y0 1,
    ce_variance_N, ce_variance_Y0 0, ce_variance_Y0 1]
  have hrad : ((1 / 2 : ℝ) * (1 / 2) ^ 2 + 1 * (1 / 4)) *
      ((1 / 2) * (1 / 2) ^ 2 + 1 * (1 / 4)) = (3 / 8 : ℝ) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]; norm_num

/-- **Counterexample to the first printed equality in Eq. (18)**: there exists a
non-degenerate `Fin 2` compound model `(N, Y)` satisfying all standing independence,
identical-distribution, $L^2$, and strict moment/variance positivity assumptions for which
`pearsonCorr X_0 X_1 P = -1 / 3`, whereas replacing `cov[Y 0 · 0, Y 0 · 1]` with the independent
cross-summand covariance `cov[Y 0 · 0, Y 1 · 0]` yields `+1 / 3 ≠ -1 / 3`. -/
theorem corelationX_printed_second_summand_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ)
      (Y : ℕ → Ω → Fin 2 → ℕ),
      IsProbabilityMeasure P ∧ Measurable N ∧ (∀ m, Measurable (Y m)) ∧
      iIndepFun Y P ∧ (∀ m, IdentDistrib (Y m) (Y 0) P P) ∧
      IndepFun N (fun ω m ↦ Y m ω) P ∧ MemLp (fun ω ↦ (N ω : ℝ)) 2 P ∧
      (∀ i : Fin 2, MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P) ∧
      0 < ∫ ω, (N ω : ℝ) ∂P ∧ 0 < Var[fun ω ↦ (N ω : ℝ); P] ∧
      (∀ i : Fin 2, 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P) ∧
      (∀ i : Fin 2, 0 < Var[fun ω ↦ (Y 0 ω i : ℝ); P]) ∧
      (∀ i : Fin 2, 0 < Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P]) ∧
      pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P = -1 / 3 ∧
      ((∫ ω, (N ω : ℝ) ∂P) *
          cov[fun ω ↦ (Y 0 ω 0 : ℝ), fun ω ↦ (Y 1 ω 0 : ℝ); P] +
        (∫ ω, (Y 0 ω 0 : ℝ) ∂P) * (∫ ω, (Y 0 ω 1 : ℝ) ∂P) *
          Var[fun ω ↦ (N ω : ℝ); P]) /
        Real.sqrt
          ((Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω 0 : ℝ) ∂P) ^ 2 +
              (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω 0 : ℝ); P]) *
            (Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω 1 : ℝ) ∂P) ^ 2 +
              (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω 1 : ℝ); P])) = 1 / 3 ∧
      ((∫ ω, (N ω : ℝ) ∂P) *
          cov[fun ω ↦ (Y 0 ω 0 : ℝ), fun ω ↦ (Y 1 ω 0 : ℝ); P] +
        (∫ ω, (Y 0 ω 0 : ℝ) ∂P) * (∫ ω, (Y 0 ω 1 : ℝ) ∂P) *
          Var[fun ω ↦ (N ω : ℝ); P]) /
        Real.sqrt
          ((Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω 0 : ℝ) ∂P) ^ 2 +
              (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω 0 : ℝ); P]) *
            (Var[fun ω ↦ (N ω : ℝ); P] * (∫ ω, (Y 0 ω 1 : ℝ) ∂P) ^ 2 +
              (∫ ω, (N ω : ℝ) ∂P) * Var[fun ω ↦ (Y 0 ω 1 : ℝ); P])) ≠
        pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ))
          (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P := by
  refine ⟨ceCarrier, inferInstance, ceProb, ceN, ceY, inferInstance,
    ce_measurable_N, ce_measurable_Y, ce_iIndep_Y, ce_ident_Y, ce_indep_NY,
    ce_memLp_N, ce_memLp_Y0, ?_, ?_, ?_, ?_, ?_, ce_pearsonCorr_X,
    ce_printed_first_rhs_eq, ?_⟩
  · rw [ce_integral_N]; norm_num
  · rw [ce_variance_N]; norm_num
  · intro i; rw [ce_integral_Y0 i]; norm_num
  · intro i; rw [ce_variance_Y0 i]; norm_num
  · intro i; rw [ce_variance_X i]; norm_num
  · rw [ce_printed_first_rhs_eq, ce_pearsonCorr_X]; norm_num

/-- **Counterexample to the unconditional `[CV(Y_i, Y_j)]^2 + FI N` formula in
Eq. (18)**: there exists a non-degenerate `Fin 2` compound model `(N, Y)` satisfying
all standing assumptions and strict moment/variance positivity for which
`pearsonCorr X_0 X_1 P = -1 / 3 < 0`, so for **every** real number `c : ℝ` (independent of any
convention for square roots of negative numbers),
`(c ^ 2 + fisherIndex N P) / √((coeffVar Y_{0,0} P ^ 2 + fisherIndex N P) *
  (coeffVar Y_{0,1} P ^ 2 + fisherIndex N P)) ≠ pearsonCorr X_0 X_1 P`. -/
theorem corelationX_printed_jointCoeffVar_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → ℕ)
      (Y : ℕ → Ω → Fin 2 → ℕ),
      IsProbabilityMeasure P ∧ Measurable N ∧ (∀ m, Measurable (Y m)) ∧
      iIndepFun Y P ∧ (∀ m, IdentDistrib (Y m) (Y 0) P P) ∧
      IndepFun N (fun ω m ↦ Y m ω) P ∧ MemLp (fun ω ↦ (N ω : ℝ)) 2 P ∧
      (∀ i : Fin 2, MemLp (fun ω ↦ (Y 0 ω i : ℝ)) 2 P) ∧
      0 < ∫ ω, (N ω : ℝ) ∂P ∧ 0 < Var[fun ω ↦ (N ω : ℝ); P] ∧
      (∀ i : Fin 2, 0 < ∫ ω, (Y 0 ω i : ℝ) ∂P) ∧
      (∀ i : Fin 2, 0 < Var[fun ω ↦ (Y 0 ω i : ℝ); P]) ∧
      (∀ i : Fin 2, 0 < Var[fun ω ↦ (equalCompoundSum N Y ω i : ℝ); P]) ∧
      pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ))
        (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P = -1 / 3 ∧
      ∀ c : ℝ,
        (c ^ 2 + fisherIndex (fun ω ↦ (N ω : ℝ)) P) /
          Real.sqrt
            ((coeffVar (fun ω ↦ (Y 0 ω 0 : ℝ)) P ^ 2 + fisherIndex (fun ω ↦ (N ω : ℝ)) P) *
              (coeffVar (fun ω ↦ (Y 0 ω 1 : ℝ)) P ^ 2 + fisherIndex (fun ω ↦ (N ω : ℝ)) P)) ≠
          pearsonCorr (fun ω ↦ (equalCompoundSum N Y ω 0 : ℝ))
            (fun ω ↦ (equalCompoundSum N Y ω 1 : ℝ)) P := by
  refine ⟨ceCarrier, inferInstance, ceProb, ceN, ceY, inferInstance,
    ce_measurable_N, ce_measurable_Y, ce_iIndep_Y, ce_ident_Y, ce_indep_NY,
    ce_memLp_N, ce_memLp_Y0, ?_, ?_, ?_, ?_, ?_, ce_pearsonCorr_X, ?_⟩
  · rw [ce_integral_N]; norm_num
  · rw [ce_variance_N]; norm_num
  · intro i; rw [ce_integral_Y0 i]; norm_num
  · intro i; rw [ce_variance_Y0 i]; norm_num
  · intro i; rw [ce_variance_X i]; norm_num
  · intro c
    rw [ce_fisherIndex_N, ce_coeffVar_sq_Y0 0, ce_coeffVar_sq_Y0 1, ce_pearsonCorr_X]
    have hrad : ((1 : ℝ) + 1 / 2) * (1 + 1 / 2) = (3 / 2 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    have hpos : 0 < (c ^ 2 + 1 / 2) / (3 / 2 : ℝ) := by positivity
    linarith

end Counterexamples

/-! ### 6. Monotonicity of Compound Dispersion and Count Correlation (Notes 1 and 2) -/

section Monotonicity

/-- For `0 < fiN` and `0 ≤ cv₁ < cv₂`, the count-correlation kernel
`√(fiN / (fiN + cv ^ 2))` strictly decreases as `cv` increases. -/
theorem sqrt_div_add_sq_lt_of_lt_right {fiN cv₁ cv₂ : ℝ} (hfi : 0 < fiN)
    (hcv₁ : 0 ≤ cv₁) (hcv : cv₁ < cv₂) :
    Real.sqrt (fiN / (fiN + cv₂ ^ 2)) < Real.sqrt (fiN / (fiN + cv₁ ^ 2)) := by
  have hsq : cv₁ ^ 2 < cv₂ ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg hcv₁, abs_of_pos (hcv₁.trans_lt hcv)]; exact hcv
  have hden₁ : 0 < fiN + cv₁ ^ 2 := add_pos_of_pos_of_nonneg hfi (sq_nonneg _)
  have hdiv_lt : fiN / (fiN + cv₂ ^ 2) < fiN / (fiN + cv₁ ^ 2) :=
    div_lt_div_of_pos_left hfi hden₁ (add_lt_add_right hsq fiN)
  exact Real.sqrt_lt_sqrt (div_nonneg hfi.le (hden₁.trans (add_lt_add_right hsq fiN)).le) hdiv_lt

/-- For `0 < cv` and `0 ≤ fi₁ < fi₂`, the count-correlation kernel
`√(fi / (fi + cv ^ 2))` strictly increases as `fi` increases. -/
theorem sqrt_div_add_sq_lt_of_lt_left {cv fi₁ fi₂ : ℝ} (hcv : 0 < cv)
    (hfi₁ : 0 ≤ fi₁) (hfi : fi₁ < fi₂) :
    Real.sqrt (fi₁ / (fi₁ + cv ^ 2)) < Real.sqrt (fi₂ / (fi₂ + cv ^ 2)) := by
  have hcv2 : 0 < cv ^ 2 := sq_pos_of_pos hcv
  have hden₁ : 0 < fi₁ + cv ^ 2 := add_pos_of_nonneg_of_pos hfi₁ hcv2
  have hden₂ : 0 < fi₂ + cv ^ 2 := add_pos (hfi₁.trans_lt hfi) hcv2
  have hdiv_lt : fi₁ / (fi₁ + cv ^ 2) < fi₂ / (fi₂ + cv ^ 2) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]; nlinarith
  exact Real.sqrt_lt_sqrt (div_nonneg hfi₁ hden₁.le) hdiv_lt

section TwoCompoundModels

variable {Ω₁ Ω₂ ι₁ ι₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {N₁ : Ω₁ → ℕ} {Y₁ : ℕ → Ω₁ → ι₁ → ℕ} {N₂ : Ω₂ → ℕ} {Y₂ : ℕ → Ω₂ → ι₂ → ℕ}
  {i₁ : ι₁} {i₂ : ι₂}

/-- **Joint monotonicity of the compound Fisher index**: across any two compound random sums with
positive count and summand means, `fisherIndex X_{i,N} P` is monotone nondecreasing in
`fisherIndex N P`, `∫ Y 0 · i ∂P`, and `fisherIndex (Y 0 · i) P`. -/
theorem fisherIndex_equalCompoundSum_coord_mono
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_ident : ∀ m, IdentDistrib (Y₁ m) (Y₁ 0) P₁ P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_ident : ∀ m, IdentDistrib (Y₂ m) (Y₂ 0) P₂ P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hY₁_Lp : MemLp (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) 2 P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hY₂_Lp : MemLp (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) 2 P₂)
    (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁) (hEY₁ : 0 < ∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁)
    (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂) (hEY₂ : 0 < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ ≤ fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂)
    (hEY : (∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁) ≤ ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_Y : fisherIndex (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁ ≤
      fisherIndex (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ ≤
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  rw [fisherIndex_equalCompoundSum_coord hN₁ hY₁_indep hY₁_ident hNY₁ hN₁_Lp hY₁_Lp hEN₁ hEY₁,
    fisherIndex_equalCompoundSum_coord hN₂ hY₂_indep hY₂_ident hNY₂ hN₂_Lp hY₂_Lp hEN₂ hEY₂]
  exact add_le_add
    (mul_le_mul hFI_N hEY hEY₁.le (fisherIndex_nonneg _ P₂ hEN₂.le)) hFI_Y

/-- **Strict monotonicity of the compound Fisher index in `fisherIndex N`**: strictly increasing
`fisherIndex N` (with nondecreasing `∫ Y 0 · i` and `fisherIndex (Y 0 · i)`) strictly increases
`fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_coord_lt_of_count_lt
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_ident : ∀ m, IdentDistrib (Y₁ m) (Y₁ 0) P₁ P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_ident : ∀ m, IdentDistrib (Y₂ m) (Y₂ 0) P₂ P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hY₁_Lp : MemLp (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) 2 P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hY₂_Lp : MemLp (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) 2 P₂)
    (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁) (hEY₁ : 0 < ∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁)
    (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂) (hEY₂ : 0 < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂)
    (hEY : (∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁) ≤ ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_Y : fisherIndex (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁ ≤
      fisherIndex (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  rw [fisherIndex_equalCompoundSum_coord hN₁ hY₁_indep hY₁_ident hNY₁ hN₁_Lp hY₁_Lp hEN₁ hEY₁,
    fisherIndex_equalCompoundSum_coord hN₂ hY₂_indep hY₂_ident hNY₂ hN₂_Lp hY₂_Lp hEN₂ hEY₂]
  have h1 : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ * (∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁) <
      fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ * ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂ :=
    (mul_lt_mul_of_pos_right hFI_N hEY₁).trans_le
      (mul_le_mul_of_nonneg_left hEY (fisherIndex_nonneg _ P₂ hEN₂.le))
  exact add_lt_add_of_lt_of_le h1 hFI_Y

/-- **Strict monotonicity of the compound Fisher index in `∫ Y 0 · i`** when `0 < Var[N₂; P₂]`:
strictly increasing the summand expectation (with nondecreasing `fisherIndex N` and
`fisherIndex (Y 0 · i)`) strictly increases `fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_coord_lt_of_summand_mean_lt
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_ident : ∀ m, IdentDistrib (Y₁ m) (Y₁ 0) P₁ P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_ident : ∀ m, IdentDistrib (Y₂ m) (Y₂ 0) P₂ P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hY₁_Lp : MemLp (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) 2 P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hY₂_Lp : MemLp (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) 2 P₂)
    (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁) (hEY₁ : 0 < ∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁)
    (hVN₂ : 0 < Var[fun ω ↦ (N₂ ω : ℝ); P₂]) (hEY₂ : 0 < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ ≤ fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂)
    (hEY : (∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁) < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_Y : fisherIndex (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁ ≤
      fisherIndex (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  have hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂ := integral_natCast_pos_of_variance_pos hN₂_Lp hVN₂
  have hFI₂_pos : 0 < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ := by
    rw [fisherIndex_def]; exact div_pos hVN₂ hEN₂
  rw [fisherIndex_equalCompoundSum_coord hN₁ hY₁_indep hY₁_ident hNY₁ hN₁_Lp hY₁_Lp hEN₁ hEY₁,
    fisherIndex_equalCompoundSum_coord hN₂ hY₂_indep hY₂_ident hNY₂ hN₂_Lp hY₂_Lp hEN₂ hEY₂]
  have h1 : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ * (∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁) <
      fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ * ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂ :=
    (mul_le_mul_of_nonneg_right hFI_N hEY₁.le).trans_lt (mul_lt_mul_of_pos_left hEY hFI₂_pos)
  exact add_lt_add_of_lt_of_le h1 hFI_Y

/-- **Strict monotonicity of the compound Fisher index in `fisherIndex (Y 0 · i)`**: strictly
increasing `fisherIndex (Y 0 · i)` (with nondecreasing `fisherIndex N` and `∫ Y 0 · i`) strictly
increases `fisherIndex X_{i,N}`. -/
theorem fisherIndex_equalCompoundSum_coord_lt_of_summand_lt
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_ident : ∀ m, IdentDistrib (Y₁ m) (Y₁ 0) P₁ P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_ident : ∀ m, IdentDistrib (Y₂ m) (Y₂ 0) P₂ P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hY₁_Lp : MemLp (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) 2 P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hY₂_Lp : MemLp (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) 2 P₂)
    (hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁) (hEY₁ : 0 < ∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁)
    (hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂) (hEY₂ : 0 < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ ≤ fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂)
    (hEY : (∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁) ≤ ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_Y : fisherIndex (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂) :
    fisherIndex (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) P₁ <
      fisherIndex (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) P₂ := by
  rw [fisherIndex_equalCompoundSum_coord hN₁ hY₁_indep hY₁_ident hNY₁ hN₁_Lp hY₁_Lp hEN₁ hEY₁,
    fisherIndex_equalCompoundSum_coord hN₂ hY₂_indep hY₂_ident hNY₂ hN₂_Lp hY₂_Lp hEN₂ hEY₂]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul hFI_N hEY hEY₁.le (fisherIndex_nonneg _ P₂ hEN₂.le)) hFI_Y

/-- **Strict decrease of `pearsonCorr X_{i,N} N` in `coeffVar (Y 0 · i)`**: across two compound
random sums with `0 < Var[N]` and `0 < ∫ Y 0 · i`, if `fisherIndex N₂ P₂ ≤ fisherIndex N₁ P₁` and
`coeffVar (Y₁ 0 · i₁) P₁ < coeffVar (Y₂ 0 · i₂) P₂`, then
`pearsonCorr X_{i₂,N₂} N₂ P₂ < pearsonCorr X_{i₁,N₁} N₁ P₁`. -/
theorem pearsonCorr_equalCompoundSum_coord_count_lt_of_coeffVar_lt
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_ident : ∀ m, IdentDistrib (Y₁ m) (Y₁ 0) P₁ P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_ident : ∀ m, IdentDistrib (Y₂ m) (Y₂ 0) P₂ P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hY₁_Lp : MemLp (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) 2 P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hY₂_Lp : MemLp (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) 2 P₂)
    (hVN₁ : 0 < Var[fun ω ↦ (N₁ ω : ℝ); P₁]) (hEY₁ : 0 < ∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁)
    (hVN₂ : 0 < Var[fun ω ↦ (N₂ ω : ℝ); P₂]) (hEY₂ : 0 < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂)
    (hFI_N : fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ ≤ fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁)
    (hCV : coeffVar (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁ < coeffVar (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) (fun ω ↦ (N₂ ω : ℝ)) P₂ <
      pearsonCorr (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) (fun ω ↦ (N₁ ω : ℝ)) P₁ := by
  have hEN₂ : 0 < ∫ ω, (N₂ ω : ℝ) ∂P₂ := integral_natCast_pos_of_variance_pos hN₂_Lp hVN₂
  have hfi₂_pos : 0 < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂ := by
    rw [fisherIndex_def]; exact div_pos hVN₂ hEN₂
  have hcv₁_nonneg : 0 ≤ coeffVar (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁ := coeffVar_nonneg _ P₁ hEY₁.le
  have hcv₂_pos : 0 < coeffVar (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂ := hcv₁_nonneg.trans_lt hCV
  rw [pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex hN₁ hY₁_indep hY₁_ident hNY₁
      hN₁_Lp hY₁_Lp hVN₁ hEY₁,
    pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex hN₂ hY₂_indep hY₂_ident hNY₂
      hN₂_Lp hY₂_Lp hVN₂ hEY₂]
  rcases eq_or_lt_of_le hFI_N with hfi_eq | hfi_lt
  · rw [hfi_eq]
    exact sqrt_div_add_sq_lt_of_lt_right (hfi_eq ▸ hfi₂_pos) hcv₁_nonneg hCV
  · exact (sqrt_div_add_sq_lt_of_lt_left hcv₂_pos hfi₂_pos.le hfi_lt).trans
      (sqrt_div_add_sq_lt_of_lt_right (hfi₂_pos.trans hfi_lt) hcv₁_nonneg hCV)

/-- **Strict increase of `pearsonCorr X_{i,N} N` in `fisherIndex N` for positive summand
variation**: across two compound random sums with `0 < Var[N]`, `0 < ∫ Y 0 · i`, and
`0 < Var[Y₂ 0 · i₂]`, if `coeffVar (Y₂ 0 · i₂) P₂ ≤ coeffVar (Y₁ 0 · i₁) P₁` and
`fisherIndex N₁ P₁ < fisherIndex N₂ P₂`, then
`pearsonCorr X_{i₁,N₁} N₁ P₁ < pearsonCorr X_{i₂,N₂} N₂ P₂`. -/
theorem pearsonCorr_equalCompoundSum_coord_count_lt_of_fisherIndex_lt
    (hN₁ : AEMeasurable N₁ P₁) (hY₁_indep : iIndepFun Y₁ P₁)
    (hY₁_ident : ∀ m, IdentDistrib (Y₁ m) (Y₁ 0) P₁ P₁)
    (hNY₁ : IndepFun N₁ (fun ω m ↦ Y₁ m ω) P₁)
    (hN₂ : AEMeasurable N₂ P₂) (hY₂_indep : iIndepFun Y₂ P₂)
    (hY₂_ident : ∀ m, IdentDistrib (Y₂ m) (Y₂ 0) P₂ P₂)
    (hNY₂ : IndepFun N₂ (fun ω m ↦ Y₂ m ω) P₂)
    (hN₁_Lp : MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P₁) (hY₁_Lp : MemLp (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) 2 P₁)
    (hN₂_Lp : MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P₂) (hY₂_Lp : MemLp (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) 2 P₂)
    (hVN₁ : 0 < Var[fun ω ↦ (N₁ ω : ℝ); P₁]) (hEY₁ : 0 < ∫ ω, (Y₁ 0 ω i₁ : ℝ) ∂P₁)
    (hVN₂ : 0 < Var[fun ω ↦ (N₂ ω : ℝ); P₂]) (hVY₂ : 0 < Var[fun ω ↦ (Y₂ 0 ω i₂ : ℝ); P₂])
    (hCV : coeffVar (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂ ≤ coeffVar (fun ω ↦ (Y₁ 0 ω i₁ : ℝ)) P₁)
    (hFI_N : fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P₂) :
    pearsonCorr (fun ω ↦ (equalCompoundSum N₁ Y₁ ω i₁ : ℝ)) (fun ω ↦ (N₁ ω : ℝ)) P₁ <
      pearsonCorr (fun ω ↦ (equalCompoundSum N₂ Y₂ ω i₂ : ℝ)) (fun ω ↦ (N₂ ω : ℝ)) P₂ := by
  have hEN₁ : 0 < ∫ ω, (N₁ ω : ℝ) ∂P₁ := integral_natCast_pos_of_variance_pos hN₁_Lp hVN₁
  have hEY₂ : 0 < ∫ ω, (Y₂ 0 ω i₂ : ℝ) ∂P₂ := integral_natCast_pos_of_variance_pos hY₂_Lp hVY₂
  have hfi₁_pos : 0 < fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P₁ := by
    rw [fisherIndex_def]; exact div_pos hVN₁ hEN₁
  have hcv₂_pos : 0 < coeffVar (fun ω ↦ (Y₂ 0 ω i₂ : ℝ)) P₂ := by
    rw [coeffVar_def]; exact div_pos (Real.sqrt_pos.mpr hVY₂) hEY₂
  rw [pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex hN₁ hY₁_indep hY₁_ident hNY₁
      hN₁_Lp hY₁_Lp hVN₁ hEY₁,
    pearsonCorr_equalCompoundSum_coord_count_eq_fisherIndex hN₂ hY₂_indep hY₂_ident hNY₂
      hN₂_Lp hY₂_Lp hVN₂ hEY₂]
  rcases eq_or_lt_of_le hCV with hcv_eq | hcv_lt
  · rw [← hcv_eq]
    exact sqrt_div_add_sq_lt_of_lt_left hcv₂_pos hfi₁_pos.le hFI_N
  · exact (sqrt_div_add_sq_lt_of_lt_right hfi₁_pos hcv₂_pos.le hcv_lt).trans
      (sqrt_div_add_sq_lt_of_lt_left hcv₂_pos hfi₁_pos.le hFI_N)

end TwoCompoundModels

/-- **Concrete witness for the `FI N` monotonicity direction in Note 2**: on a single probability
space with fixed i.i.d. multinomial summands `Y` (`0 < coeffVar (Y 0 · 0) P`), there exist two
`AEMeasurable` counts `N₁, N₂` independent of `Y` with
`0 < fisherIndex N₁ P < fisherIndex N₂ P` such that
`pearsonCorr (equalCompoundSum N₁ Y · 0) N₁ P < pearsonCorr (equalCompoundSum N₂ Y · 0) N₂ P`. -/
theorem note2_fisherIndex_count_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : Ω → ℕ)
      (Y : ℕ → Ω → Fin 2 → ℕ),
      IsProbabilityMeasure P ∧ Measurable N₁ ∧ Measurable N₂ ∧ (∀ m, Measurable (Y m)) ∧
      iIndepFun Y P ∧ (∀ m, IdentDistrib (Y m) (Y 0) P P) ∧
      IndepFun N₁ (fun ω m ↦ Y m ω) P ∧ IndepFun N₂ (fun ω m ↦ Y m ω) P ∧
      MemLp (fun ω ↦ (N₁ ω : ℝ)) 2 P ∧ MemLp (fun ω ↦ (N₂ ω : ℝ)) 2 P ∧
      MemLp (fun ω ↦ (Y 0 ω 0 : ℝ)) 2 P ∧
      0 < Var[fun ω ↦ (N₁ ω : ℝ); P] ∧ 0 < Var[fun ω ↦ (N₂ ω : ℝ); P] ∧
      0 < Var[fun ω ↦ (Y 0 ω 0 : ℝ); P] ∧
      fisherIndex (fun ω ↦ (N₁ ω : ℝ)) P < fisherIndex (fun ω ↦ (N₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (equalCompoundSum N₁ Y ω 0 : ℝ)) (fun ω ↦ (N₁ ω : ℝ)) P <
        pearsonCorr (fun ω ↦ (equalCompoundSum N₂ Y ω 0 : ℝ)) (fun ω ↦ (N₂ ω : ℝ)) P := by
  let N₂ : ceCarrier → ℕ := fun ω ↦ 2 * ceN ω
  have hN₂_meas : Measurable N₂ := (measurable_of_countable (2 * ·)).comp ce_measurable_N
  have hN₂_indep : IndepFun N₂ (fun ω m ↦ ceY m ω) ceProb :=
    ce_indep_NY.comp (measurable_of_countable (2 * ·)) measurable_id
  have hN₂_cast : (fun ω : ceCarrier ↦ (N₂ ω : ℝ)) = fun ω ↦ 2 * (ceN ω : ℝ) := by
    ext ω; simp [N₂]
  have hN₂_Lp : MemLp (fun ω : ceCarrier ↦ (N₂ ω : ℝ)) 2 ceProb := by
    rw [hN₂_cast]; exact ce_memLp_N.const_mul 2
  have hVN₂ : Var[fun ω : ceCarrier ↦ (N₂ ω : ℝ); ceProb] = 2 := by
    rw [hN₂_cast, variance_const_mul, ce_variance_N]; norm_num
  have hEN₂ : ∫ ω : ceCarrier, (N₂ ω : ℝ) ∂ceProb = 2 := by
    rw [hN₂_cast, integral_const_mul, ce_integral_N]; norm_num
  have hFI_N₂ : fisherIndex (fun ω : ceCarrier ↦ (N₂ ω : ℝ)) ceProb = 1 := by
    rw [fisherIndex_def, hVN₂, hEN₂]; norm_num
  refine ⟨ceCarrier, inferInstance, ceProb, ceN, N₂, ceY, inferInstance,
    ce_measurable_N, hN₂_meas, ce_measurable_Y, ce_iIndep_Y, ce_ident_Y,
    ce_indep_NY, hN₂_indep, ce_memLp_N, hN₂_Lp, ce_memLp_Y0 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ce_variance_N]; norm_num
  · rw [hVN₂]; norm_num
  · rw [ce_variance_Y0 0]; norm_num
  · rw [ce_fisherIndex_N, hFI_N₂]; norm_num
  · exact pearsonCorr_equalCompoundSum_coord_count_lt_of_fisherIndex_lt
      ce_measurable_N.aemeasurable ce_iIndep_Y ce_ident_Y ce_indep_NY
      hN₂_meas.aemeasurable ce_iIndep_Y ce_ident_Y hN₂_indep
      ce_memLp_N (ce_memLp_Y0 0) hN₂_Lp (ce_memLp_Y0 0)
      (by rw [ce_variance_N]; norm_num) (by rw [ce_integral_Y0 0]; norm_num)
      (by rw [hVN₂]; norm_num) (by rw [ce_variance_Y0 0]; norm_num)
      le_rfl (by rw [ce_fisherIndex_N, hFI_N₂]; norm_num)

end Monotonicity

end Papers.arxiv_1612_02978

end

end
