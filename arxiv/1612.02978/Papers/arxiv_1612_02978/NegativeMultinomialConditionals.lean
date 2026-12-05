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
public import Papers.arxiv_1612_02978.NegativeMultinomialPgf

/-!
# Bivariate Conditional Distributions and Regression of Compound Negative Multinomial Sums

This module formalizes items 6 and 7 of Theorem 3 in Section 3.2 of
Pavlina K. Jordanova, *Multivariate compounds with equal number of summands*
(`arXiv:1612.02978v1`) under standard Lean axioms:

1. **Bivariate conditional PMFs (Eq. (42))**:
   - `cond_prob_equalCompoundSum_negativeMultinomial_coord_of_ne_zero` (case `xⱼ ≠ 0`),
   - `cond_prob_equalCompoundSum_negativeMultinomial_coord_of_eq_zero_of_ne_zero`
     (case `xⱼ = 0`, `xᵢ ≠ 0`),
   - `cond_prob_equalCompoundSum_negativeMultinomial_coord_zero_zero` (case `xⱼ = 0`, `xᵢ = 0`).
2. **Conditional regression identity (Eq. (43))**:
   - `integrable_and_cond_integral_equalCompoundSum_negativeMultinomial_coord`,
   - `cond_integral_equalCompoundSum_negativeMultinomial_coord_eq_ratio`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_1612_02978

/-! ### 1. Private Helpers for Negative Multinomial Conditional Series -/

section ConditionalSeriesHelpers

private lemma gamma_nat_add_div_gamma_nat {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Real.Gamma ((k : ℝ) + (r : ℝ)) / Real.Gamma (r : ℝ) =
      ((r - 1 + k).factorial : ℝ) / ((r - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hr)
  have h1 : (k : ℝ) + ((m.succ : ℕ) : ℝ) = ((k + m : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have h2 : ((m.succ : ℕ) : ℝ) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  simp [Nat.add_comm k m]

private lemma hasSum_factorial_div_mul_pow {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    HasSum (fun k : ℕ ↦ (((r - 1 + k).factorial : ℝ) / (k.factorial : ℝ)) * (1 - b) ^ k)
      (((r - 1).factorial : ℝ) / b ^ r) := by
  have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (Nat.cast_nonneg r) hb hb1
  have hpgf := TauCeti.Probability.hasSum_pgf
    (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) b) (t := 1) (by norm_num)
  rw [TauCeti.Probability.pgf_one] at hpgf
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hpgf
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrfact_ne : (((r - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (r - 1).factorial_ne_zero
  have hbr_ne : b ^ r ≠ 0 := pow_ne_zero r hb.ne'
  have hterm : ∀ k : ℕ,
      (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) b).real {k} * (1 : ℝ) ^ k *
        (((r - 1).factorial : ℝ) / b ^ r) =
      (((r - 1 + k).factorial : ℝ) / (k.factorial : ℝ)) * (1 - b) ^ k := fun k ↦ by
    rw [one_pow, mul_one,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg r) hb hb1 k,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr_ne,
      show b.rpow (r : ℝ) = b ^ r from Real.rpow_natCast b r]
    have hkfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc Real.Gamma ((k : ℝ) + (r : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (r : ℝ)) *
          b ^ r * (1 - b) ^ k * (((r - 1).factorial : ℝ) / b ^ r)
        = (Real.Gamma ((k : ℝ) + (r : ℝ)) / Real.Gamma (r : ℝ)) / (k.factorial : ℝ) *
          (b ^ r / b ^ r) * (1 - b) ^ k * ((r - 1).factorial : ℝ) := by ring
      _ = (((r - 1 + k).factorial : ℝ) / ((r - 1).factorial : ℝ)) / (k.factorial : ℝ) *
          1 * (1 - b) ^ k * ((r - 1).factorial : ℝ) := by
          rw [gamma_nat_add_div_gamma_nat hr k, div_self hbr_ne]
      _ = (((r - 1 + k).factorial : ℝ) / (k.factorial : ℝ)) * (1 - b) ^ k := by
          field_simp [hrfact_ne, hkfact_ne]
  have hmul := (hpgf.mul_right (((r - 1).factorial : ℝ) / b ^ r)).congr_fun fun k ↦ (hterm k).symm
  rwa [one_mul] at hmul

private lemma integrable_and_integral_natCast_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → ℕ} (hZ : AEMeasurable Z μ)
    (hsum : Summable (fun m : ℕ ↦ (m : ℝ) * μ.real {ω | Z ω = m})) :
    Integrable (fun ω ↦ (Z ω : ℝ)) μ ∧
      (∫ ω, (Z ω : ℝ) ∂μ) = ∑' m : ℕ, (m : ℝ) * μ.real {ω | Z ω = m} := by
  have hfib_null (m : ℕ) : NullMeasurableSet {ω | Z ω = m} μ :=
    hZ.nullMeasurable (measurableSet_singleton m)
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun m : ℕ ↦ {ω | Z ω = m}) :=
    fun _ _ hmn ↦ Disjoint.aedisjoint (disjoint_left.mpr fun _ h1 h2 ↦ hmn (h1.symm.trans h2))
  have hiUnion : (⋃ m : ℕ, {ω | Z ω = m}) = Set.univ := by
    ext ω
    simp
  have hnonneg : ∀ m : ℕ, 0 ≤ (m : ℝ) * μ.real {ω | Z ω = m} := fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hlint_fib (m : ℕ) :
      (∫⁻ ω in {ω | Z ω = m}, ENNReal.ofReal (Z ω : ℝ) ∂μ) =
        ENNReal.ofReal ((m : ℝ) * μ.real {ω | Z ω = m}) := by
    have hae : ∀ᵐ ω ∂(μ.restrict {ω | Z ω = m}),
        ENNReal.ofReal (Z ω : ℝ) = ENNReal.ofReal (m : ℝ) := by
      filter_upwards [ae_restrict_mem₀ (hfib_null m)] with ω hω
      change Z ω = m at hω
      rw [hω]
    rw [lintegral_congr_ae hae, setLIntegral_const, ENNReal.ofReal_mul (Nat.cast_nonneg m),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hlint_total : (∫⁻ ω, ENNReal.ofReal (Z ω : ℝ) ∂μ) =
      ENNReal.ofReal (∑' m : ℕ, (m : ℝ) * μ.real {ω | Z ω = m}) := by
    calc (∫⁻ ω, ENNReal.ofReal (Z ω : ℝ) ∂μ)
        = ∫⁻ ω in Set.univ, ENNReal.ofReal (Z ω : ℝ) ∂μ := by rw [Measure.restrict_univ]
      _ = ∫⁻ ω in ⋃ m : ℕ, {ω | Z ω = m}, ENNReal.ofReal (Z ω : ℝ) ∂μ := by rw [hiUnion]
      _ = ∑' m : ℕ, ∫⁻ ω in {ω | Z ω = m}, ENNReal.ofReal (Z ω : ℝ) ∂μ :=
          lintegral_iUnion₀ hfib_null hdisj _
      _ = ∑' m : ℕ, ENNReal.ofReal ((m : ℝ) * μ.real {ω | Z ω = m}) := tsum_congr hlint_fib
      _ = ENNReal.ofReal (∑' m : ℕ, (m : ℝ) * μ.real {ω | Z ω = m}) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum).symm
  have hZ_meas : AEStronglyMeasurable (fun ω ↦ (Z ω : ℝ)) μ :=
    ((measurable_from_nat (α := ℝ)).comp_aemeasurable hZ).aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun ω ↦ (Z ω : ℝ)) μ := by
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ ‖(Z ω : ℝ)‖ₑ) = fun ω ↦ ENNReal.ofReal (Z ω : ℝ) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hnorm, hlint_total]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hZ_meas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hZ_meas,
    hlint_total, ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

end ConditionalSeriesHelpers

/-! ### 2. Bivariate Conditional Distributions and Regression Identity (Items 6–7) -/

section ConditionalsAndRegression

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

private def singleCoordEmb (j : ι) : Unit ↪ ι :=
  ⟨fun _ ↦ j, fun _ _ _ ↦ rfl⟩

private def pairCoordEmb {i j : ι} (hij : i ≠ j) : Fin 2 ↪ ι :=
  ⟨![i, j], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩

private lemma subNMnSuccessProb_singleCoordEmb (p₀ : ℝ) (p : ι → ℝ≥0) (j : ι) :
    subNMnSuccessProb p₀ p (singleCoordEmb j) = p₀ / (p₀ + (p j : ℝ)) := by
  rw [subNMnSuccessProb_def]
  change p₀ / (p₀ + ∑ _u : Unit, (p j : ℝ)) = _
  rw [Fintype.sum_unique]

private lemma coe_subNMnCellWeights_singleCoordEmb {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (p : ι → ℝ≥0) (j : ι) :
    (subNMnCellWeights p₀ p (singleCoordEmb j) () : ℝ) = (p j : ℝ) / (p₀ + (p j : ℝ)) := by
  rw [coe_subNMnCellWeights hp₀]
  change (p j : ℝ) / (p₀ + ∑ _u : Unit, (p j : ℝ)) = _
  rw [Fintype.sum_unique]

private lemma subNMnSuccessProb_pairCoordEmb {p₀ : ℝ} (p : ι → ℝ≥0) {i j : ι} (hij : i ≠ j) :
    subNMnSuccessProb p₀ p (pairCoordEmb hij) = p₀ / (p₀ + (p i : ℝ) + (p j : ℝ)) := by
  rw [subNMnSuccessProb_def]
  change p₀ / (p₀ + ∑ m : Fin 2, (p (![i, j] m) : ℝ)) = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]

private lemma coe_subNMnCellWeights_pairCoordEmb_zero {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (p : ι → ℝ≥0) {i j : ι} (hij : i ≠ j) :
    (subNMnCellWeights p₀ p (pairCoordEmb hij) 0 : ℝ) =
      (p i : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ)) := by
  rw [coe_subNMnCellWeights hp₀]
  change (p i : ℝ) / (p₀ + ∑ m : Fin 2, (p (![i, j] m) : ℝ)) = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]

private lemma coe_subNMnCellWeights_pairCoordEmb_one {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (p : ι → ℝ≥0) {i j : ι} (hij : i ≠ j) :
    (subNMnCellWeights p₀ p (pairCoordEmb hij) 1 : ℝ) =
      (p j : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ)) := by
  rw [coe_subNMnCellWeights hp₀]
  change (p j : ℝ) / (p₀ + ∑ m : Fin 2, (p (![i, j] m) : ℝ)) = _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]

private lemma prob_coord_eq_of_ne_zero [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (j : ι) {xⱼ : ℕ} (hxⱼ : xⱼ ≠ 0) :
    P.real {ω | equalCompoundSum N Y ω j = xⱼ} =
      ((p j : ℝ) / (p₀ + (p j : ℝ))) ^ xⱼ / (xⱼ.factorial : ℝ) *
        ∑' n : ℕ, if n = 0 then 0 else
          (((s * n + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
            (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} := by
  have hset : {ω | equalCompoundSum N Y ω j = xⱼ} =
      {ω | (fun m : Unit ↦ equalCompoundSum N Y ω (singleCoordEmb j m)) = fun _ ↦ xⱼ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, Unique.forall_iff]
    rfl
  have hne : (fun _ : Unit ↦ xⱼ) ≠ 0 := fun h ↦ hxⱼ (congr_fun h ())
  rw [hset, prob_equalCompoundSum_negativeMultinomial_subvector_of_ne_zero hN hY_indep hY_law hNY
    hs hp₀ hp_sum (singleCoordEmb j) hne]
  simp only [Fintype.prod_unique, Fintype.sum_unique,
    subNMnSuccessProb_singleCoordEmb, coe_subNMnCellWeights_singleCoordEmb hp₀.le]
  have htsum : (∑' n : ℕ, if n = 0 then 0 else
      (((s * n + xⱼ - 1).factorial : ℝ) / ((xⱼ.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
        (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) =
      (∑' n : ℕ, if n = 0 then 0 else
        (((s * n + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
          (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) / (xⱼ.factorial : ℝ) := by
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> ring
  rw [htsum]
  ring

private lemma prob_coord_eq_zero [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (j : ι) :
    P.real {ω | equalCompoundSum N Y ω j = 0} =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (p₀ + (p j : ℝ))) := by
  have hset : {ω | equalCompoundSum N Y ω j = 0} =
      {ω | (fun m : Unit ↦ equalCompoundSum N Y ω (singleCoordEmb j m)) = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, Unique.forall_iff, Pi.zero_apply]
    rfl
  rw [hset, prob_equalCompoundSum_negativeMultinomial_subvector_eq_zero hN hY_indep hY_law hNY
    hp₀ hp_sum (singleCoordEmb j), subNMnSuccessProb_singleCoordEmb]

private lemma prob_pair_eq_of_ne_zero [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {i j : ι} (hij : i ≠ j) {xᵢ xⱼ : ℕ} (hne : ![xᵢ, xⱼ] ≠ 0) :
    P.real ({ω | equalCompoundSum N Y ω i = xᵢ} ∩ {ω | equalCompoundSum N Y ω j = xⱼ}) =
      ((p i : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ xᵢ *
        ((p j : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ xⱼ /
        ((xᵢ.factorial : ℝ) * (xⱼ.factorial : ℝ)) *
        ∑' n : ℕ, if n = 0 then 0 else
          (((s * n + xᵢ + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
            (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} := by
  have hset : {ω | equalCompoundSum N Y ω i = xᵢ} ∩ {ω | equalCompoundSum N Y ω j = xⱼ} =
      {ω | (fun m : Fin 2 ↦ equalCompoundSum N Y ω (pairCoordEmb hij m)) = ![xᵢ, xⱼ]} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  rw [hset, prob_equalCompoundSum_negativeMultinomial_subvector_of_ne_zero hN hY_indep hY_law hNY
    hs hp₀ hp_sum (pairCoordEmb hij) hne]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    subNMnSuccessProb_pairCoordEmb, coe_subNMnCellWeights_pairCoordEmb_zero hp₀.le,
    coe_subNMnCellWeights_pairCoordEmb_one hp₀.le]
  have htsum : (∑' n : ℕ, if n = 0 then 0 else
      (((s * n + (xᵢ + xⱼ) - 1).factorial : ℝ) /
        (((xᵢ.factorial : ℝ) * (xⱼ.factorial : ℝ)) * ((s * n - 1).factorial : ℝ))) *
        (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) =
      (∑' n : ℕ, if n = 0 then 0 else
        (((s * n + xᵢ + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
          (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) /
        ((xᵢ.factorial : ℝ) * (xⱼ.factorial : ℝ)) := by
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    split_ifs
    · ring
    · rw [Nat.add_assoc]
      ring
  rw [htsum]
  ring

private lemma prob_pair_eq_zero [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) {i j : ι} (hij : i ≠ j) :
    P.real ({ω | equalCompoundSum N Y ω i = 0} ∩ {ω | equalCompoundSum N Y ω j = 0}) =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) := by
  have hset : {ω | equalCompoundSum N Y ω i = 0} ∩ {ω | equalCompoundSum N Y ω j = 0} =
      {ω | (fun m : Fin 2 ↦ equalCompoundSum N Y ω (pairCoordEmb hij m)) = 0} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two, Pi.zero_apply]
    rfl
  rw [hset, prob_equalCompoundSum_negativeMultinomial_subvector_eq_zero hN hY_indep hY_law hNY
    hp₀ hp_sum (pairCoordEmb hij), subNMnSuccessProb_pairCoordEmb]

omit [IsProbabilityMeasure P] in
private lemma cond_prob_coord_eq_div [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    {i j : ι} (xᵢ xⱼ : ℕ) :
    (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]).real {ω | equalCompoundSum N Y ω i = xᵢ} =
      P.real ({ω | equalCompoundSum N Y ω i = xᵢ} ∩ {ω | equalCompoundSum N Y ω j = xⱼ}) /
        P.real {ω | equalCompoundSum N Y ω j = xⱼ} := by
  have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  have hB_null : NullMeasurableSet {ω | equalCompoundSum N Y ω j = xⱼ} P :=
    ((measurable_pi_apply j).comp_aemeasurable hX_meas).nullMeasurable (measurableSet_singleton xⱼ)
  change (P[|{ω | equalCompoundSum N Y ω j = xⱼ}]).real
    {ω | equalCompoundSum N Y ω i = xᵢ} = _
  rw [ProbabilityTheory.cond, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.restrict_apply₀' hB_null,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

/-- **Theorem 3, Item 6 (Eq. (42), case `xⱼ ≠ 0`)**: conditional PMF of
`equalCompoundSum N Y · i` given `equalCompoundSum N Y · j = xⱼ` (`xⱼ ≠ 0`, `i ≠ j`). -/
theorem cond_prob_equalCompoundSum_negativeMultinomial_coord_of_ne_zero [Fintype ι] {s : ℕ}
    {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {i j : ι} (hij : i ≠ j) (xᵢ : ℕ) {xⱼ : ℕ} (hxⱼ : xⱼ ≠ 0)
    (hc : P {ω | equalCompoundSum N Y ω j = xⱼ} ≠ 0) :
    (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]).real {ω | equalCompoundSum N Y ω i = xᵢ} =
      (1 / (xᵢ.factorial : ℝ)) *
        ((p₀ + (p j : ℝ)) / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ xⱼ *
        ((p i : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ xᵢ *
        (∑' n : ℕ, if n = 0 then 0 else
          (((s * n + xᵢ + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
            (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) /
        (∑' n : ℕ, if n = 0 then 0 else
          (((s * n + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
            (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) := by
  have hP_pos : 0 < P.real {ω | equalCompoundSum N Y ω j = xⱼ} :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc)
  have hden := prob_coord_eq_of_ne_zero hN hY_indep hY_law hNY hs hp₀ hp_sum j hxⱼ
  have hpj_ne : (p j : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_pow hxⱼ, zero_div, zero_mul] at hden
    linarith
  set D : ℝ := ∑' n : ℕ, if n = 0 then 0 else
    (((s * n + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
      (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}
  have hD_ne : D ≠ 0 := by
    intro hD0
    rw [hD0, mul_zero] at hden
    linarith
  have hne : ![xᵢ, xⱼ] ≠ 0 := fun h0 ↦ hxⱼ (congr_fun h0 1)
  have hnum := prob_pair_eq_of_ne_zero hN hY_indep hY_law hNY hs hp₀ hp_sum hij hne
  rw [cond_prob_coord_eq_div hN hY_law xᵢ xⱼ, hnum, hden]
  have hden1 : 0 < p₀ + (p j : ℝ) := by positivity
  have hden2 : 0 < p₀ + (p i : ℝ) + (p j : ℝ) := by positivity
  have hxᵢ_ne : (xᵢ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xᵢ.factorial_ne_zero
  have hxⱼ_ne : (xⱼ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xⱼ.factorial_ne_zero
  rw [div_pow, div_pow, div_pow, div_pow]
  field_simp [hden1.ne', hden2.ne', hpj_ne, hxᵢ_ne, hxⱼ_ne, hD_ne]

/-- **Theorem 3, Item 6 (Eq. (42), case `xⱼ = 0`, `xᵢ ≠ 0`)**: conditional PMF of
`equalCompoundSum N Y · i` at `xᵢ ≠ 0` given `equalCompoundSum N Y · j = 0` (`i ≠ j`). -/
theorem cond_prob_equalCompoundSum_negativeMultinomial_coord_of_eq_zero_of_ne_zero [Fintype ι]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {i j : ι} (hij : i ≠ j) {xᵢ : ℕ} (hxᵢ : xᵢ ≠ 0) :
    (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← 0]).real {ω | equalCompoundSum N Y ω i = xᵢ} =
      ((p i : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ xᵢ /
        TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (p₀ + (p j : ℝ))) *
        ∑' n : ℕ, if n = 0 then 0 else
          (((s * n + xᵢ - 1).factorial : ℝ) / ((xᵢ.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
            (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} := by
  have hne : ![xᵢ, 0] ≠ 0 := fun h0 ↦ hxᵢ (congr_fun h0 0)
  have hnum := prob_pair_eq_of_ne_zero hN hY_indep hY_law hNY hs hp₀ hp_sum hij hne
  have hden := prob_coord_eq_zero hN hY_indep hY_law hNY hp₀ hp_sum j
  rw [cond_prob_coord_eq_div hN hY_law xᵢ 0, hnum, hden]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.add_zero]
  have htsum : (∑' n : ℕ, if n = 0 then 0 else
      (((s * n + xᵢ - 1).factorial : ℝ) / ((xᵢ.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
        (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) =
      (∑' n : ℕ, if n = 0 then 0 else
        (((s * n + xᵢ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
          (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) /
        (xᵢ.factorial : ℝ) := by
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> ring
  rw [htsum]
  ring

/-- **Theorem 3, Item 6 (Eq. (42), case `xⱼ = 0`, `xᵢ = 0`)**: conditional
probability that `equalCompoundSum N Y · i = 0` given `equalCompoundSum N Y · j = 0` (`i ≠ j`). -/
theorem cond_prob_equalCompoundSum_negativeMultinomial_coord_zero_zero [Fintype ι]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {i j : ι} (hij : i ≠ j) :
    (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← 0]).real {ω | equalCompoundSum N Y ω i = 0} =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) /
        TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (p₀ + (p j : ℝ))) := by
  rw [cond_prob_coord_eq_div hN hY_law 0 0,
    prob_pair_eq_zero hN hY_indep hY_law hNY hp₀ hp_sum hij,
    prob_coord_eq_zero hN hY_indep hY_law hNY hp₀ hp_sum j]

/-- **Theorem 3, Item 7 (integrability and conditional expectation Eq. (43))**:
for every `1 ≤ xⱼ` (`i ≠ j`) with `P {ω | equalCompoundSum N Y ω j = xⱼ} ≠ 0` and any count law
`N : Ω → ℕ`, `equalCompoundSum N Y · i` is conditionally integrable given
`equalCompoundSum N Y · j = xⱼ` and satisfies
`∫ ω, equalCompoundSum N Y ω i ∂P[|equalCompoundSum N Y · j ← xⱼ] =
  (p i / p j) * (xⱼ + 1) * P.real {equalCompoundSum N Y · j = xⱼ + 1} /
    P.real {equalCompoundSum N Y · j = xⱼ}`. -/
theorem integrable_and_cond_integral_equalCompoundSum_negativeMultinomial_coord [Fintype ι]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {i j : ι} (hij : i ≠ j) {xⱼ : ℕ} (hxⱼ : 1 ≤ xⱼ)
    (hc : P {ω | equalCompoundSum N Y ω j = xⱼ} ≠ 0) :
    Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
      P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ] ∧
    (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]) =
      ((p i : ℝ) / (p j : ℝ)) * ((xⱼ + 1 : ℕ) : ℝ) *
        (P.real {ω | equalCompoundSum N Y ω j = xⱼ + 1} /
          P.real {ω | equalCompoundSum N Y ω j = xⱼ}) := by
  have hxⱼ_ne : xⱼ ≠ 0 := by omega
  have hP_pos : 0 < P.real {ω | equalCompoundSum N Y ω j = xⱼ} :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc)
  have hden := prob_coord_eq_of_ne_zero hN hY_indep hY_law hNY hs hp₀ hp_sum j hxⱼ_ne
  have hpj_pos : 0 < (p j : ℝ) := by
    refine (p j).coe_nonneg.lt_of_ne' fun h0 ↦ ?_
    rw [h0, zero_div, zero_pow hxⱼ_ne, zero_div, zero_mul] at hden
    linarith
  set D : ℝ := ∑' n : ℕ, if n = 0 then 0 else
    (((s * n + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
      (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}
  have hD_pos : 0 < D := by
    have hD_nonneg : 0 ≤ D := tsum_nonneg fun n ↦ by
      split_ifs
      · exact le_rfl
      · positivity
    refine hD_nonneg.lt_of_ne' fun hD0 ↦ ?_
    rw [hD0, mul_zero] at hden
    linarith
  set b : ℝ := (p₀ + (p j : ℝ)) / (p₀ + (p i : ℝ) + (p j : ℝ))
  set a : ℝ := (p i : ℝ) / (p₀ + (p i : ℝ) + (p j : ℝ))
  have hden1 : 0 < p₀ + (p j : ℝ) := by positivity
  have hden2 : 0 < p₀ + (p i : ℝ) + (p j : ℝ) := by positivity
  have hb_pos : 0 < b := div_pos hden1 hden2
  have hb_le_one : b ≤ 1 := (div_le_one hden2).mpr (by linarith [(p i).coe_nonneg])
  have h1_sub_b : 1 - b = a := by
    dsimp only [b, a]
    field_simp [hden2.ne']
    ring
  set C : ℝ := (a * b ^ xⱼ) / D
  have hC_nonneg : 0 ≤ C := by positivity
  let f : ℕ → ℕ → ℝ := fun n k ↦
    if n = 0 then 0 else
      (((s * n + k + xⱼ).factorial : ℝ) / ((k.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
        (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} * a ^ k
  have hf_nonneg : ∀ n k : ℕ, 0 ≤ f n k := fun n k ↦ by
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · positivity
  have hinner_hasSum : ∀ n : ℕ, HasSum (fun k : ℕ ↦ f n k)
      (if n = 0 then 0 else
        (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
          (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} / b ^ (xⱼ + 1)) := fun n ↦ by
    dsimp only [f]
    split_ifs with hn0
    · exact hasSum_zero
    · have hr : 1 ≤ s * n + xⱼ + 1 := by omega
      have hgeom := hasSum_factorial_div_mul_pow hr hb_pos hb_le_one
      rw [h1_sub_b] at hgeom
      set w : ℝ := (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) *
        P.real {ω | N ω = n} / ((s * n - 1).factorial : ℝ)
      have hgeom' := hgeom.mul_left w
      have hterm_eq : ∀ k : ℕ,
          (((s * n + k + xⱼ).factorial : ℝ) / ((k.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
            (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} * a ^ k =
          w * ((((s * n + xⱼ + 1 - 1 + k).factorial : ℝ) / (k.factorial : ℝ)) * a ^ k) :=
        fun k ↦ by
          have hidx : s * n + xⱼ + 1 - 1 + k = s * n + k + xⱼ := by omega
          rw [hidx]
          dsimp only [w]
          ring
      convert hgeom'.congr_fun hterm_eq using 1
      have hidx1 : s * n + xⱼ + 1 - 1 = s * n + xⱼ := by omega
      have hpow_ratio : (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) / b ^ (n * s) =
          (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) := by
        rw [← div_pow]
        congr 1
        dsimp only [b]
        field_simp [hden1.ne', hden2.ne']
      have hpow_split : b ^ (s * n + xⱼ + 1) = b ^ (n * s) * b ^ (xⱼ + 1) := by
        rw [show s * n + xⱼ + 1 = n * s + (xⱼ + 1) by ring, pow_add]
      rw [hidx1, hpow_split]
      dsimp only [w]
      symm
      have hsn_fact_ne : ((s * n - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (s * n - 1).factorial_ne_zero
      calc (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n} /
            ((s * n - 1).factorial : ℝ) *
            (((s * n + xⱼ).factorial : ℝ) / (b ^ (n * s) * b ^ (xⱼ + 1)))
          = ((p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) / b ^ (n * s)) *
              (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
              P.real {ω | N ω = n} / b ^ (xⱼ + 1) := by
              field_simp [hsn_fact_ne, pow_ne_zero (n * s) hb_pos.ne',
                pow_ne_zero (xⱼ + 1) hb_pos.ne']
        _ = (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
              (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) *
              P.real {ω | N ω = n} / b ^ (xⱼ + 1) := by
              rw [hpow_ratio]
              ring
  set Num1 : ℝ := ∑' n : ℕ, if n = 0 then 0 else
    (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
      (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}
  have hNum1_hasSum : HasSum (fun n : ℕ ↦ ∑' k : ℕ, f n k) (Num1 / b ^ (xⱼ + 1)) := by
    have hcongr : (fun n : ℕ ↦ ∑' k : ℕ, f n k) = fun n : ℕ ↦
        (if n = 0 then 0 else
          (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
            (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) / b ^ (xⱼ + 1) := by
      ext n
      rw [(hinner_hasSum n).tsum_eq]
      split_ifs <;> simp
    rw [hcongr]
    have hNum1_summable : Summable (fun n : ℕ ↦ if n = 0 then 0 else
        (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
          (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) := by
      let ν₁ := TauCeti.Probability.negativeMultinomialMeasure (s : ℝ)
        (subNMnSuccessProb p₀ p (singleCoordEmb j)) (subNMnCellWeights p₀ p (singleCoordEmb j))
      let ρ := P.map N
      have : IsProbabilityMeasure ν₁ :=
        TauCeti.Probability.isProbabilityMeasure_negativeMultinomialMeasure (Nat.cast_nonneg s)
          (subNMnSuccessProb_pos hp₀ p (singleCoordEmb j))
          (subNMnSuccessProb_add_sum_cellWeights hp₀ p (singleCoordEmb j))
      have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
      let y1 : Unit → ℕ := fun _ ↦ xⱼ + 1
      have hy1_ne : y1 ≠ 0 := fun h ↦ by
        have h0 : xⱼ + 1 = 0 := congr_fun h ()
        omega
      have hsum_conv : Summable (fun n : ℕ ↦ ρ.real {n} * (ν₁.convolutionPower n).real {y1}) := by
        have hsum_ρ : Summable (fun n : ℕ ↦ ρ.real {n}) := by
          simpa using (TauCeti.Probability.hasSum_pgf ρ (t := 1) (by norm_num)).summable
        exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
          (fun n ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hsum_ρ
      have hcoeff_pos : 0 < ((p j : ℝ) / (p₀ + (p j : ℝ))) ^ (xⱼ + 1) /
          ((xⱼ + 1).factorial : ℝ) := by
        have : (0 : ℝ) < ((xⱼ + 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (xⱼ + 1).factorial_pos
        positivity
      have hterm_conv : ∀ n : ℕ,
          ρ.real {n} * (ν₁.convolutionPower n).real {y1} =
            (((p j : ℝ) / (p₀ + (p j : ℝ))) ^ (xⱼ + 1) / ((xⱼ + 1).factorial : ℝ)) *
              (if n = 0 then 0 else
                (((s * n + xⱼ).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
                  (p₀ / (p₀ + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) := fun n ↦ by
        by_cases hn0 : n = 0
        · subst hn0
          simp [Measure.convolutionPower_zero, measureReal_def, hy1_ne.symm]
        · simp only [hn0, ↓reduceIte]
          have hjs_pos : 1 ≤ s * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hs.ne' hn0)
          have hjs_real : (n : ℝ) * (s : ℝ) = ((s * n : ℕ) : ℝ) := by push_cast; ring
          have hconv : (ν₁.convolutionPower n).real {y1} =
              TauCeti.Probability.negativeMultinomialWeightReal ((s * n : ℕ) : ℝ)
                (subNMnSuccessProb p₀ p (singleCoordEmb j))
                (subNMnCellWeights p₀ p (singleCoordEmb j)) y1 := by
            rw [convolutionPower_negativeMultinomialMeasure (Nat.cast_nonneg s)
                  (subNMnSuccessProb_pos hp₀ p (singleCoordEmb j))
                  (subNMnSuccessProb_add_sum_cellWeights hp₀ p (singleCoordEmb j)) n,
              hjs_real,
              TauCeti.Probability.negativeMultinomialMeasure_real_singleton
                (Nat.cast_nonneg _) (subNMnSuccessProb_pos hp₀ p (singleCoordEmb j))
                (subNMnSuccessProb_add_sum_cellWeights hp₀ p (singleCoordEmb j))]
          rw [hconv, TauCeti.Probability.negativeMultinomialWeightReal_of_ne_zero
            (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hjs_pos))]
          simp only [Fintype.prod_unique, Fintype.sum_unique, y1,
            subNMnSuccessProb_singleCoordEmb, coe_subNMnCellWeights_singleCoordEmb hp₀.le]
          have hgamma : ((s * n : ℕ) : ℝ) + ((xⱼ + 1 : ℕ) : ℝ) =
              ((xⱼ + 1 : ℕ) : ℝ) + ((s * n : ℕ) : ℝ) := add_comm _ _
          have hidx_x1 : s * n - 1 + (xⱼ + 1) = s * n + xⱼ := by omega
          have hpre_n : N ⁻¹' {n} = {ω | N ω = n} := rfl
          rw [hgamma, div_mul_eq_div_div, gamma_nat_add_div_gamma_nat hjs_pos (xⱼ + 1), hidx_x1,
            Real.rpow_natCast, mul_comm s n,
            measureReal_def, Measure.map_apply_of_aemeasurable hN (measurableSet_singleton n),
            hpre_n, ← measureReal_def]
          ring
      simp_rw [hterm_conv] at hsum_conv
      exact (summable_mul_left_iff hcoeff_pos.ne').mp hsum_conv
    exact (hNum1_summable.hasSum).div_const (b ^ (xⱼ + 1))
  have hrow_summable : ∀ n : ℕ, Summable (fun k : ℕ ↦ f n k) := fun n ↦ (hinner_hasSum n).summable
  have hcol_summable : ∀ k : ℕ, Summable (fun n : ℕ ↦ f n k) := fun k ↦
    Summable.of_nonneg_of_le (fun n ↦ hf_nonneg n k)
      (fun n ↦ (hrow_summable n).le_tsum k fun m _ ↦ hf_nonneg n m)
      hNum1_hasSum.summable
  have hshift_term : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) *
        (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]).real
          {ω | equalCompoundSum N Y ω i = k + 1} =
        C * ∑' n : ℕ, f n k := fun k ↦ by
    rw [cond_prob_equalCompoundSum_negativeMultinomial_coord_of_ne_zero
      hN hY_indep hY_law hNY hs hp₀ hp_sum hij (k + 1) hxⱼ_ne hc]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hfact_k1 : (((k + 1).factorial : ℝ)) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have htsum_pull : (∑' n : ℕ, f n k) =
        (∑' n : ℕ, if n = 0 then 0 else
          (((s * n + (k + 1) + xⱼ - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
            (p₀ / (p₀ + (p i : ℝ) + (p j : ℝ))) ^ (n * s) * P.real {ω | N ω = n}) *
          (a ^ k / (k.factorial : ℝ)) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      dsimp only [f]
      split_ifs with hn0
      · simp
      · have hidx : s * n + (k + 1) + xⱼ - 1 = s * n + k + xⱼ := by omega
        rw [hidx]
        ring
    rw [htsum_pull, hfact_k1]
    change ((k + 1 : ℕ) : ℝ) *
        (1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * b ^ xⱼ * a ^ (k + 1) * _ / D) =
      (a * b ^ xⱼ / D) * (_ * (a ^ k / (k.factorial : ℝ)))
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pow_succ a k]
    field_simp [hk_ne, hk1_ne, hD_pos.ne']
  have hcol_ennreal :
      (∑' k : ℕ, ENNReal.ofReal (∑' n : ℕ, f n k)) =
        ENNReal.ofReal (Num1 / b ^ (xⱼ + 1)) := by
    have h1 : ∀ k : ℕ, ENNReal.ofReal (∑' n : ℕ, f n k) = ∑' n : ℕ, ENNReal.ofReal (f n k) :=
      fun k ↦ ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nonneg n k) (hcol_summable k)
    have h2 : ∀ n : ℕ, ENNReal.ofReal (∑' k : ℕ, f n k) = ∑' k : ℕ, ENNReal.ofReal (f n k) :=
      fun n ↦ ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hf_nonneg n k) (hrow_summable n)
    simp_rw [h1]
    rw [tsum_comm]
    simp_rw [← h2, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ tsum_nonneg fun k ↦ hf_nonneg n k) hNum1_hasSum.summable, hNum1_hasSum.tsum_eq]
  have hcol_tsum_sum : Summable (fun k : ℕ ↦ ∑' n : ℕ, f n k) := by
    have hne_top : (∑' k : ℕ, ENNReal.ofReal (∑' n : ℕ, f n k)) ≠ ⊤ := by
      rw [hcol_ennreal]
      exact ENNReal.ofReal_ne_top
    have hsum_toReal := ENNReal.summable_toReal hne_top
    refine hsum_toReal.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hf_nonneg n k)
  have hcol_tsum_eq : (∑' k : ℕ, ∑' n : ℕ, f n k) = Num1 / b ^ (xⱼ + 1) := by
    have hnonneg_col : ∀ k : ℕ, 0 ≤ ∑' n : ℕ, f n k := fun k ↦ tsum_nonneg fun n ↦ hf_nonneg n k
    have h1 := ENNReal.ofReal_tsum_of_nonneg hnonneg_col hcol_tsum_sum
    rw [hcol_ennreal] at h1
    have hNum1_nonneg : 0 ≤ Num1 / b ^ (xⱼ + 1) := by
      rw [← hNum1_hasSum.tsum_eq]
      exact tsum_nonneg fun n ↦ tsum_nonneg fun k ↦ hf_nonneg n k
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnonneg_col) hNum1_nonneg).mp h1
  have hsum_pos_shift : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) *
        (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]).real
          {ω | equalCompoundSum N Y ω i = k + 1}) := by
    simp_rw [hshift_term]
    exact hcol_tsum_sum.mul_left C
  have hsum_all : Summable (fun m : ℕ ↦
      (m : ℝ) *
        (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]).real
          {ω | equalCompoundSum N Y ω i = m}) :=
    (summable_nat_add_iff 1).mp hsum_pos_shift
  let μ_c := P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]
  have : IsProbabilityMeasure μ_c := cond_isProbabilityMeasure hc
  have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  have hXi_c : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) μ_c := by
    rw [show μ_c = cond P {ω | equalCompoundSum N Y ω j = xⱼ} from rfl,
      ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable hX_meas).restrict.smul_measure _
  obtain ⟨hint_c, hint_eq⟩ := integrable_and_integral_natCast_eq_tsum hXi_c hsum_all
  refine ⟨hint_c, ?_⟩
  rw [hint_eq, hsum_all.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  simp_rw [hshift_term]
  rw [tsum_mul_left, hcol_tsum_eq]
  have hidx_x1 : ∀ n : ℕ, s * n + (xⱼ + 1) - 1 = s * n + xⱼ := fun n ↦ by omega
  have hprob1 : P.real {ω | equalCompoundSum N Y ω j = xⱼ + 1} =
      ((p j : ℝ) / (p₀ + (p j : ℝ))) ^ (xⱼ + 1) / ((xⱼ + 1).factorial : ℝ) * Num1 := by
    have h := prob_coord_eq_of_ne_zero hN hY_indep hY_law hNY hs hp₀ hp_sum j
      (by omega : xⱼ + 1 ≠ 0)
    simp_rw [hidx_x1] at h
    exact h
  rw [hden, hprob1]
  have hfact_x1 : (((xⱼ + 1).factorial : ℝ)) = ((xⱼ + 1 : ℕ) : ℝ) * (xⱼ.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hxⱼ_ne : (xⱼ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xⱼ.factorial_ne_zero
  have hxⱼ1_ne : ((xⱼ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [C, a, b]
  rw [hfact_x1, pow_succ ((p j : ℝ) / (p₀ + (p j : ℝ))) xⱼ, pow_succ]
  field_simp [hpj_pos.ne', hden1.ne', hden2.ne', hD_pos.ne', hxⱼ_ne, hxⱼ1_ne]

/-- **Theorem 3, Item 7 (Eq. (43))**: conditional regression identity
`E[X_{i,N} | X_{j,N} = xⱼ] = (p i / p j) * (xⱼ + 1) * P(X_{j,N} = xⱼ + 1) / P(X_{j,N} = xⱼ)`
for every `1 ≤ xⱼ` (`i ≠ j`) with `P {ω | equalCompoundSum N Y ω j = xⱼ} ≠ 0`. -/
theorem cond_integral_equalCompoundSum_negativeMultinomial_coord_eq_ratio [Fintype ι]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {i j : ι} (hij : i ≠ j) {xⱼ : ℕ} (hxⱼ : 1 ≤ xⱼ)
    (hc : P {ω | equalCompoundSum N Y ω j = xⱼ} ≠ 0) :
    (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xⱼ]) =
      ((p i : ℝ) / (p j : ℝ)) * ((xⱼ + 1 : ℕ) : ℝ) *
        (P.real {ω | equalCompoundSum N Y ω j = xⱼ + 1} /
          P.real {ω | equalCompoundSum N Y ω j = xⱼ}) :=
  (integrable_and_cond_integral_equalCompoundSum_negativeMultinomial_coord
    hN hY_indep hY_law hNY hs hp₀ hp_sum hij hxⱼ hc).2

end ConditionalsAndRegression

end Papers.arxiv_1612_02978

end
