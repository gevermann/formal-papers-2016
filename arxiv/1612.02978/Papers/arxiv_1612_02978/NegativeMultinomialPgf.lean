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
public import Papers.arxiv_1612_02978.GeneralPgf
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeMultinomial.Basic

import Mathlib.Data.Nat.Factorial.Cast
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.NegativeMultinomial.Aggregation
import TauCeti.Probability.Distributions.NegativeMultinomial.Convolution
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Generating-Function and Mass Properties of Compound Negative Multinomial Sums

This module formalizes items 1, 2, 3, 8, and 9 of Theorem 3 in
`Pliska2016.tex` (`arXiv:1612.02978v1`, Section 3.2), describing multivariate compound random sums
`equalCompoundSum N Y` whose i.i.d. summands follow a negative multinomial distribution
`TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p`:

1. **Joint probability generating function** (`vecPgf_equalCompoundSum_negativeMultinomial`,
   Eq. (36)): substitution of the negative multinomial PGF into $G_{sN}$.
2. **Joint probability mass function** (`prob_equalCompoundSum_negativeMultinomial_eq_zero` and
   `prob_equalCompoundSum_negativeMultinomial_of_ne_zero`, Eq. (37)): exact zero atom
   $G_{sN}(p_0)$ and positive-support series over $\{N = j\}$.
3. **Subset marginal laws, PGFs, and PMFs** (`subNMnSuccessProb`, `subNMnCellWeights`,
   `map_subvector_negativeMultinomialMeasure`,
   `hasLaw_equalCompoundSum_negativeMultinomial_subvector`,
   `vecPgf_equalCompoundSum_negativeMultinomial_subvector`,
   `prob_equalCompoundSum_negativeMultinomial_subvector_eq_zero`,
   `prob_equalCompoundSum_negativeMultinomial_subvector_of_ne_zero`, Eq. (35),
   Eq. (38), Eq. (39)).
4. **Total coordinate sum and sum-conditioned binomial law**
   (`hasLaw_sum_equalCompoundSum_negativeMultinomial`,
   `pgf_sum_equalCompoundSum_negativeMultinomial`,
   `map_cond_equalCompoundSum_negativeMultinomial_given_sum`).

## Source correspondence

* `Pliska2016.tex`, Section 3.2, Eq. (35) (line 526):
  `subNMnSuccessProb`, `subNMnCellWeights`, `map_subvector_negativeMultinomialMeasure`.
* `Pliska2016.tex`, Section 3.2, Theorem 3, item 1 (Eq. (36), lines 540–543):
  `vecPgf_equalCompoundSum_negativeMultinomial`.
* `Pliska2016.tex`, Section 3.2, Theorem 3, item 2 (Eq. (37), lines 544–562):
  `prob_equalCompoundSum_negativeMultinomial_eq_zero`,
  `prob_equalCompoundSum_negativeMultinomial_of_ne_zero`.
* `Pliska2016.tex`, Section 3.2, Theorem 3, item 3 (Eq. (38),
  Eq. (39), lines 563–587):
  `hasLaw_equalCompoundSum_negativeMultinomial_subvector`,
  `vecPgf_equalCompoundSum_negativeMultinomial_subvector`,
  `prob_equalCompoundSum_negativeMultinomial_subvector_eq_zero`,
  `prob_equalCompoundSum_negativeMultinomial_subvector_of_ne_zero`.
* `Pliska2016.tex`, Section 3.2, Theorem 3, item 8 (line 614):
  `hasLaw_sum_equalCompoundSum_negativeMultinomial`,
  `pgf_sum_equalCompoundSum_negativeMultinomial`.
* `Pliska2016.tex`, Section 3.2, Theorem 3, item 9 (line 615):
  `map_cond_equalCompoundSum_negativeMultinomial_given_sum`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_1612_02978

/-! ### 1. Negative Multinomial PGF, Convolution Power, and Subvector Parameters -/

section NegativeMultinomialHelpers

private lemma sum_mul_lt_one_of_abs_le_one {ι : Type*} [Fintype ι] {p₀ : ℝ} (hp₀ : 0 < p₀)
    {p : ι → ℝ≥0} (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    ∑ i, (p i : ℝ) * z i < 1 := by
  have hle : ∑ i, (p i : ℝ) * z i ≤ ∑ i, (p i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (p i).coe_nonneg ((le_abs_self (z i)).trans (hz i))
  linarith

private lemma integral_prod_pow_pi_poissonMeasure {ι : Type*} [Fintype ι] (μ : ι → ℝ≥0)
    (z : ι → ℝ) :
    (∫ k : ι → ℕ, ∏ i, z i ^ k i ∂Measure.pi fun i ↦ poissonMeasure (μ i)) =
      Real.exp (∑ i, (μ i : ℝ) * (z i - 1)) := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : ι) (k : ℕ) ↦ z i ^ k)]
  have hcoord : ∀ i : ι, (∫ k : ℕ, z i ^ k ∂poissonMeasure (μ i)) =
      Real.exp ((μ i : ℝ) * (z i - 1)) := fun i ↦ by
    rw [← TauCeti.Probability.pgf_def (fun k : ℕ ↦ k) (poissonMeasure (μ i)) (z i)]
    exact TauCeti.Probability.pgf_poissonMeasure (μ i) (z i)
  simp_rw [hcoord, Real.exp_sum]

/-- Multivariate probability generating function of `TauCeti.Probability.negativeMultinomialMeasure`
on the unit hypercube `[-1, 1]^ι`. -/
theorem vecPgf_negativeMultinomialMeasure {ι : Type*} [Fintype ι] {r p₀ : ℝ} (hr : 0 ≤ r)
    (hp₀ : 0 < p₀) {p : ι → ℝ≥0} (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf id (TauCeti.Probability.negativeMultinomialMeasure r p₀ p) z =
      (p₀ / (1 - ∑ i, (p i : ℝ) * z i)) ^ r := by
  have hsum_lt : ∑ i, (p i : ℝ) * z i < 1 := sum_mul_lt_one_of_abs_le_one hp₀ hp_sum hz
  have hden_pos : 0 < 1 - ∑ i, (p i : ℝ) * z i := sub_pos.mpr hsum_lt
  rcases hr.eq_or_lt with rfl | hr
  · rw [TauCeti.Probability.negativeMultinomialMeasure_zero hp₀ hp_sum, vecPgf_def,
      integral_dirac, Real.rpow_zero]
    simp
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hr hp₀
  have hmeas_pi : Measurable fun x : ℝ ↦
      Measure.pi (fun i : ι ↦ poissonMeasure (p i * Real.toNNReal x)) :=
    TauCeti.Probability.measurable_pi_poissonMeasure_mul_toNNReal p
  have hnorm_eq : ∀ (x : ℝ) (k : ι → ℕ), ‖∏ i : ι, z i ^ k i‖ = ∏ i : ι, |z i| ^ k i :=
    fun _ k ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_congr rfl fun i _ ↦ abs_pow (z i) (k i)
  have hint_bind : Integrable (fun k : ι → ℕ ↦ ∏ i : ι, z i ^ k i)
      ((ProbabilityTheory.gammaMeasure r p₀).bind
        (fun lam ↦ Measure.pi (fun i ↦ poissonMeasure (p i * Real.toNNReal lam)))) := by
    rw [Measure.integrable_bind_iff hmeas_pi Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun _ ↦
        integrable_prod_pow_of_abs_le_one aemeasurable_id hz, ?_⟩
    have hnorm_int : ∀ x : ℝ, (∫ k : ι → ℕ, ‖∏ i : ι, z i ^ k i‖ ∂Measure.pi
        (fun i ↦ poissonMeasure (p i * Real.toNNReal x))) =
        Real.exp (∑ i : ι, ((p i * Real.toNNReal x : ℝ≥0) : ℝ) * (|z i| - 1)) := fun x ↦ by
      simp_rw [hnorm_eq x]
      exact integral_prod_pow_pi_poissonMeasure _ _
    simp_rw [hnorm_int]
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (p i * Real.toNNReal x).coe_nonneg (sub_nonpos.mpr (hz i))
  rw [TauCeti.Probability.negativeMultinomialMeasure_of_pos hr hp₀ hp_sum, vecPgf_def]
  simp only [id_eq]
  rw [Measure.integral_bind hmeas_pi.aemeasurable hint_bind]
  have hae : (fun x : ℝ ↦ ∫ k : ι → ℕ, ∏ i : ι, z i ^ k i ∂Measure.pi
      (fun i ↦ poissonMeasure (p i * Real.toNNReal x))) =ᵐ[ProbabilityTheory.gammaMeasure r p₀]
      fun x : ℝ ↦ Real.exp (((∑ i, (p i : ℝ) * z i) - (1 - p₀)) * x) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure r p₀] with x hx
    rw [integral_prod_pow_pi_poissonMeasure]
    congr 1
    simp only [NNReal.coe_mul, Real.coe_toNNReal x hx.le, mul_sub, mul_one,
      Finset.sum_sub_distrib]
    simp_rw [mul_right_comm _ x _]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hp1 : ∑ i, (p i : ℝ) = 1 - p₀ := by linarith
    rw [hp1]
    ring
  rw [integral_congr_ae hae]
  have hrate : (∑ i, (p i : ℝ) * z i) - (1 - p₀) < p₀ := by linarith
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hr hp₀ hrate
  simp only [mgf, id_eq] at hmgf
  rw [hmgf]
  have hbase : 1 - ((∑ i, (p i : ℝ) * z i) - (1 - p₀)) / p₀ =
      (1 - ∑ i, (p i : ℝ) * z i) / p₀ := by
    field_simp [hp₀.ne']
    ring
  rw [hbase, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- Natural-shape specialization of `vecPgf_negativeMultinomialMeasure`. -/
theorem vecPgf_negativeMultinomialMeasure_nat {ι : Type*} [Fintype ι] (s : ℕ) {p₀ : ℝ}
    (hp₀ : 0 < p₀) {p : ι → ℝ≥0} (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf id (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) z =
      (p₀ / (1 - ∑ i, (p i : ℝ) * z i)) ^ s := by
  rw [vecPgf_negativeMultinomialMeasure (Nat.cast_nonneg s) hp₀ hp_sum hz, Real.rpow_natCast]

/-- The `n`-th convolution power of `negativeMultinomialMeasure r p₀ p` (`0 ≤ r`, valid weights)
scales the shape parameter by `n`. -/
theorem convolutionPower_negativeMultinomialMeasure {ι : Type*} [Fintype ι] {r p₀ : ℝ}
    (hr : 0 ≤ r) (hp₀ : 0 < p₀) {p : ι → ℝ≥0} (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (n : ℕ) :
    (TauCeti.Probability.negativeMultinomialMeasure r p₀ p).convolutionPower n =
      TauCeti.Probability.negativeMultinomialMeasure ((n : ℝ) * r) p₀ p := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Nat.cast_zero, zero_mul,
      TauCeti.Probability.negativeMultinomialMeasure_zero hp₀ hp_sum]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih,
      TauCeti.Probability.negativeMultinomialMeasure_conv_negativeMultinomialMeasure
        (mul_nonneg (Nat.cast_nonneg n) hr) hr]
    congr 1
    push_cast
    ring

private lemma gamma_nat_div_gamma_nat {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Real.Gamma ((a + b : ℕ) : ℝ) / Real.Gamma (a : ℝ) =
      ((a + b - 1).factorial : ℝ) / ((a - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ha)
  have h1 : ((m.succ + b : ℕ) : ℝ) = ((m + b : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  have h2 : ((m.succ : ℕ) : ℝ) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  simp

/-- Rescaled stopping probability `ρ₀ = p₀ / (p₀ + ∑ m, p (e m))` for a subset of categories
`e : κ ↪ ι`. -/
def subNMnSuccessProb {ι κ : Type*} [Fintype κ] (p₀ : ℝ) (p : ι → ℝ≥0) (e : κ ↪ ι) : ℝ :=
  p₀ / (p₀ + ∑ m : κ, (p (e m) : ℝ))

/-- Definitional unfolding formula for `subNMnSuccessProb`. -/
theorem subNMnSuccessProb_def {ι κ : Type*} [Fintype κ] (p₀ : ℝ) (p : ι → ℝ≥0) (e : κ ↪ ι) :
    subNMnSuccessProb p₀ p e = p₀ / (p₀ + ∑ m : κ, (p (e m) : ℝ)) := (rfl)

/-- Rescaled category weights `ρ m = p (e m) / (p₀ + ∑ r, p (e r))` for a subset of categories
`e : κ ↪ ι`. -/
def subNMnCellWeights {ι κ : Type*} [Fintype κ] (p₀ : ℝ) (p : ι → ℝ≥0) (e : κ ↪ ι) : κ → ℝ≥0 :=
  fun m ↦ Real.toNNReal ((p (e m) : ℝ) / (p₀ + ∑ r : κ, (p (e r) : ℝ)))

/-- Real-valued coordinate formula for `subNMnCellWeights`. -/
@[simp, grind =]
theorem coe_subNMnCellWeights {ι κ : Type*} [Fintype κ] {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (p : ι → ℝ≥0) (e : κ ↪ ι) (m : κ) :
    (subNMnCellWeights p₀ p e m : ℝ) = (p (e m) : ℝ) / (p₀ + ∑ r : κ, (p (e r) : ℝ)) :=
  Real.coe_toNNReal _ (by positivity)

/-- Positivity of `subNMnSuccessProb p₀ p e` when `0 < p₀`. -/
theorem subNMnSuccessProb_pos {ι κ : Type*} [Fintype κ] {p₀ : ℝ} (hp₀ : 0 < p₀)
    (p : ι → ℝ≥0) (e : κ ↪ ι) :
    0 < subNMnSuccessProb p₀ p e := by
  rw [subNMnSuccessProb_def]
  exact div_pos hp₀ (add_pos_of_pos_of_nonneg hp₀ (Finset.sum_nonneg fun _ _ ↦ (p _).coe_nonneg))

/-- Normalization identity `subNMnSuccessProb p₀ p e + ∑ m, subNMnCellWeights p₀ p e m = 1`. -/
theorem subNMnSuccessProb_add_sum_cellWeights {ι κ : Type*} [Fintype κ] {p₀ : ℝ} (hp₀ : 0 < p₀)
    (p : ι → ℝ≥0) (e : κ ↪ ι) :
    subNMnSuccessProb p₀ p e + ∑ m : κ, (subNMnCellWeights p₀ p e m : ℝ) = 1 := by
  have hden : 0 < p₀ + ∑ m : κ, (p (e m) : ℝ) :=
    add_pos_of_pos_of_nonneg hp₀ (Finset.sum_nonneg fun _ _ ↦ (p _).coe_nonneg)
  rw [subNMnSuccessProb_def]
  simp_rw [coe_subNMnCellWeights hp₀.le, ← Finset.sum_div, ← add_div]
  exact div_self hden.ne'

/-- Identity `subNMnSuccessProb p₀ p e = 1 - ∑ m, subNMnCellWeights p₀ p e m`
(Eq. (38)). -/
theorem subNMnSuccessProb_eq_one_sub_sum {ι κ : Type*} [Fintype κ] {p₀ : ℝ} (hp₀ : 0 < p₀)
    (p : ι → ℝ≥0) (e : κ ↪ ι) :
    subNMnSuccessProb p₀ p e = 1 - ∑ m : κ, (subNMnCellWeights p₀ p e m : ℝ) := by
  linarith [subNMnSuccessProb_add_sum_cellWeights hp₀ p e]

private lemma subNMn_ratio_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {p₀ : ℝ} (hp₀ : 0 < p₀)
    {p : ι → ℝ≥0} (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (e : κ ↪ ι) (z : κ → ℝ) :
    p₀ / (1 - ∑ i : ι, (p i : ℝ) * embedOnes e z i) =
      subNMnSuccessProb p₀ p e / (1 - ∑ m : κ, (subNMnCellWeights p₀ p e m : ℝ) * z m) := by
  classical
  have hden_pos : 0 < p₀ + ∑ m : κ, (p (e m) : ℝ) :=
    add_pos_of_pos_of_nonneg hp₀ (Finset.sum_nonneg fun _ _ ↦ (p _).coe_nonneg)
  have hsub : Finset.univ.map e ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
  have hsplit : ∑ i : ι, (p i : ℝ) * embedOnes e z i =
      (∑ i ∈ Finset.univ \ Finset.univ.map e, (p i : ℝ)) +
        ∑ m : κ, (p (e m) : ℝ) * z m := by
    rw [← Finset.sum_sdiff (s₁ := Finset.univ.map e) (s₂ := Finset.univ)
      (f := fun i : ι ↦ (p i : ℝ) * embedOnes e z i) hsub, Finset.sum_map, add_comm]
    have h1 : (∑ i ∈ Finset.univ \ Finset.univ.map e, (p i : ℝ) * embedOnes e z i) =
        ∑ i ∈ Finset.univ \ Finset.univ.map e, (p i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ Set.range e := by
        rintro ⟨m, rfl⟩
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_map_of_mem e (Finset.mem_univ m))
      rw [embedOnes_apply_of_notMem e z hnot, mul_one]
    have h2 : (∑ m : κ, (p (e m) : ℝ) * embedOnes e z (e m)) = ∑ m : κ, (p (e m) : ℝ) * z m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [embedOnes_apply_emb e z m]
    rw [h1, h2]
    ring
  have hsplit_p : (∑ i ∈ Finset.univ \ Finset.univ.map e, (p i : ℝ)) +
      ∑ m : κ, (p (e m) : ℝ) = ∑ i : ι, (p i : ℝ) := by
    rw [← Finset.sum_sdiff (s₁ := Finset.univ.map e) (s₂ := Finset.univ)
      (f := fun i : ι ↦ (p i : ℝ)) hsub, Finset.sum_map, add_comm]
  rw [hsplit, subNMnSuccessProb_def]
  simp_rw [coe_subNMnCellWeights hp₀.le, div_mul_eq_mul_div, ← Finset.sum_div]
  have hnum_eq : 1 - ((∑ i ∈ Finset.univ \ Finset.univ.map e, (p i : ℝ)) +
      ∑ m : κ, (p (e m) : ℝ) * z m) =
      (p₀ + ∑ m : κ, (p (e m) : ℝ)) - ∑ m : κ, (p (e m) : ℝ) * z m := by linarith
  rw [hnum_eq]
  field_simp [hden_pos.ne']

/-- Marginal law of a subvector `(k (e m))_{m : κ}` under `negativeMultinomialMeasure r p₀ p`
(Eq. (35)). -/
theorem map_subvector_negativeMultinomialMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r p₀ : ℝ} (hr : 0 ≤ r) (hp₀ : 0 < p₀) {p : ι → ℝ≥0} (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (e : κ ↪ ι) :
    (TauCeti.Probability.negativeMultinomialMeasure r p₀ p).map (fun k m ↦ k (e m)) =
      TauCeti.Probability.negativeMultinomialMeasure r
        (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e) := by
  let n := Fintype.card κ
  let equiv : κ ≃ Fin n := Fintype.equivFin κ
  let embFin : (κ → ℕ) ↪ (Fin n → ℕ) :=
    ⟨fun v j ↦ v (equiv.symm j), fun u v h ↦ funext fun m ↦ by
      simpa using congr_fun h (equiv m)⟩
  have hsub_pos := subNMnSuccessProb_pos hp₀ p e
  have hsub_sum := subNMnSuccessProb_add_sum_cellWeights hp₀ p e
  have := TauCeti.Probability.isProbabilityMeasure_negativeMultinomialMeasure hr hp₀ hp_sum
  have := TauCeti.Probability.isProbabilityMeasure_negativeMultinomialMeasure hr hsub_pos hsub_sum
  let μ₁ : Measure (Fin n → ℕ) :=
    ((TauCeti.Probability.negativeMultinomialMeasure r p₀ p).map (fun k m ↦ k (e m))).map embFin
  let μ₂ : Measure (Fin n → ℕ) :=
    (TauCeti.Probability.negativeMultinomialMeasure r
      (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e)).map embFin
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance)
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hpgf_eq : ∀ z : Fin n → ℝ, (∀ j, |z j| ≤ 1) →
      vecPgf id μ₁ z = vecPgf id μ₂ z := fun z hz ↦ by
    let zκ : κ → ℝ := fun m ↦ z (equiv m)
    have hzκ : ∀ m, |zκ m| ≤ 1 := fun m ↦ hz (equiv m)
    have h1 : vecPgf id μ₁ z =
        vecPgf id (TauCeti.Probability.negativeMultinomialMeasure r p₀ p) (embedOnes e zκ) := by
      dsimp only [μ₁]
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        vecPgf_map (X := (⇑embFin) ∘ (fun k : ι → ℕ ↦ fun m : κ ↦ k (e m)))
          Measurable.of_discrete.aemeasurable,
        vecPgf_def, vecPgf_def]
      refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
      change (∏ j : Fin n, z j ^ k (e (equiv.symm j))) = ∏ i : ι, embedOnes e zκ i ^ k i
      have hprod_fin : (∏ j : Fin n, z j ^ k (e (equiv.symm j))) = ∏ m : κ, zκ m ^ k (e m) :=
        (equiv.prod_comp fun j : Fin n ↦ z j ^ k (e (equiv.symm j))).symm.trans
          (Finset.prod_congr rfl fun m _ ↦ by simp [zκ])
      rw [hprod_fin, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
      · rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun m _ ↦ by rw [embedOnes_apply_emb]
      · intro j _ hj
        have hj_not : j ∉ Set.range e := fun ⟨m, hm⟩ ↦
          hj (Finset.mem_map.mpr ⟨m, Finset.mem_univ m, hm⟩)
        simp [embedOnes_apply_of_notMem e zκ hj_not]
    have h2 : vecPgf id μ₂ z =
        vecPgf id (TauCeti.Probability.negativeMultinomialMeasure r
          (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e)) zκ := by
      dsimp only [μ₂]
      rw [vecPgf_map (X := embFin) Measurable.of_discrete.aemeasurable, vecPgf_def, vecPgf_def]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only [id_eq, embFin, Function.Embedding.coeFn_mk]
      exact (equiv.prod_comp fun j : Fin n ↦ z j ^ v (equiv.symm j)).symm.trans
        (Finset.prod_congr rfl fun m _ ↦ by simp [zκ])
    rw [h1, h2, vecPgf_negativeMultinomialMeasure hr hp₀ hp_sum,
      vecPgf_negativeMultinomialMeasure hr hsub_pos hsub_sum hzκ, subNMn_ratio_eq hp₀ hp_sum e zκ]
    intro i
    by_cases hi : i ∈ Set.range e
    · rcases hi with ⟨m, rfl⟩
      rw [embedOnes_apply_emb]
      exact hzκ m
    · rw [embedOnes_apply_of_notMem e zκ hi, abs_one]
  have hnhds : (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) ∈ 𝓝 (0 : Fin n → ℝ) :=
    set_pi_mem_nhds Set.finite_univ fun _ _ ↦
      Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hev : vecPgf id μ₁ =ᶠ[𝓝 (0 : Fin n → ℝ)] vecPgf id μ₂ :=
    Filter.eventuallyEq_of_mem hnhds fun z hz ↦
      hpgf_eq z fun j ↦
        abs_le.mpr ⟨(Set.mem_Ioo.mp (hz j (Set.mem_univ j))).1.le,
          (Set.mem_Ioo.mp (hz j (Set.mem_univ j))).2.le⟩
  have hμ_eq : μ₁ = μ₂ := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ {y}) (measure_ne_top μ₂ {y})).mp ?_
    rw [← measureReal_def, ← measureReal_def]
    have hprod_ne : (∏ j : Fin n, ((y j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (y j).factorial_ne_zero
    have h1 := multiSliceDeriv_vecPgf_zero (μ := μ₁) (X := (id : (Fin n → ℕ) → Fin n → ℕ))
      aemeasurable_id y
    have h2 := multiSliceDeriv_vecPgf_zero (μ := μ₂) (X := (id : (Fin n → ℕ) → Fin n → ℕ))
      aemeasurable_id y
    rw [eventuallyEq_multiSliceDeriv hev y] at h1
    exact mul_left_cancel₀ hprod_ne (h1.symm.trans h2)
  refine Measure.ext_of_singleton fun v ↦ ?_
  have hpre : embFin ⁻¹' {embFin v} = {v} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hm := congr_fun h (equiv m)
    change u (equiv.symm (equiv m)) = v (equiv.symm (equiv m)) at hm
    simpa only [Equiv.symm_apply_apply] using hm
  have h1 := Measure.map_apply (f := embFin)
    (μ := (TauCeti.Probability.negativeMultinomialMeasure r p₀ p).map (fun k m ↦ k (e m)))
    Measurable.of_discrete (measurableSet_singleton (embFin v))
  have h2 := Measure.map_apply (f := embFin)
    (μ := TauCeti.Probability.negativeMultinomialMeasure r
      (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e))
    Measurable.of_discrete (measurableSet_singleton (embFin v))
  rw [hpre] at h1 h2
  have hμ_sing : μ₁ {embFin v} = μ₂ {embFin v} := by rw [hμ_eq]
  rw [← h1, ← h2, hμ_sing]

end NegativeMultinomialHelpers

/-! ### 2. Joint PGF and Joint PMF of Compound Negative Multinomial Sums (Theorem 3, Items 1–2) -/

section JointPgfAndPmf

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

/-- **Theorem 3, Item 1 (Eq. (36))**: joint PGF of `equalCompoundSum N Y` with i.i.d.
negative multinomial summands `NMn(s, p₀, p)` on `[-1, 1]^ι`. -/
theorem vecPgf_equalCompoundSum_negativeMultinomial [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf (equalCompoundSum N Y) P z =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (1 - ∑ i, (p i : ℝ) * z i)) := by
  have hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m ↦ (hY_law m).identDistrib (hY_law 0)
  rw [vecPgf_equalCompoundSum hN hY_indep hY_ident hNY hz, HasLaw.vecPgf_eq (hY_law 0),
    vecPgf_negativeMultinomialMeasure_nat s hp₀ hp_sum hz, pgf_mul_const_left]

/-- **Theorem 3, Item 2 (zero atom)**: probability mass of `equalCompoundSum N Y` at `0`. -/
theorem prob_equalCompoundSum_negativeMultinomial_eq_zero [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) :
    P.real {ω | equalCompoundSum N Y ω = 0} =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P p₀ := by
  rw [← vecPgf_zero (aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable),
    vecPgf_equalCompoundSum_negativeMultinomial hN hY_indep hY_law hNY hp₀ hp_sum
      (fun _ ↦ by simp)]
  simp

/-- **Theorem 3, Item 2 (Eq. (37))**: joint probability mass function of
`equalCompoundSum N Y` at any nonzero count vector `x ≠ 0`. -/
theorem prob_equalCompoundSum_negativeMultinomial_of_ne_zero [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {x : ι → ℕ} (hx : x ≠ 0) :
    P.real {ω | equalCompoundSum N Y ω = x} =
      (∏ i, (p i : ℝ) ^ x i) *
        ∑' j : ℕ, if j = 0 then 0 else
          (((s * j + ∑ i, x i - 1).factorial : ℝ) /
            ((∏ i, ((x i).factorial : ℝ)) * ((s * j - 1).factorial : ℝ))) *
          p₀ ^ (j * s) * P.real {ω | N ω = j} := by
  let ν : Measure (ι → ℕ) := TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p
  let ρ : Measure ℕ := P.map N
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeMultinomialMeasure
      (Nat.cast_nonneg s) hp₀ hp_sum
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have hlaw := hasLaw_equalCompoundSum_of_hasLaw hY_indep hY_law ⟨hN, rfl⟩ hNY
  have hpre_x : (equalCompoundSum N Y) ⁻¹' {x} = {ω | equalCompoundSum N Y ω = x} := rfl
  rw [measureReal_def, ← hpre_x,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton x),
    hlaw.map_eq, compoundMeasure_def, ← measureReal_def,
    Measure.bind_apply_real Measurable.of_discrete.aemeasurable (measurableSet_singleton x)
      (Eventually.of_forall fun n ↦ measure_ne_top (ν.convolutionPower n) {x})]
  have hint : Integrable (fun j : ℕ ↦ (ν.convolutionPower j).real {x}) ρ :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  rw [integral_countable hint, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simp [Measure.convolutionPower_zero, measureReal_def, hx.symm]
  · simp only [hj, ↓reduceIte, smul_eq_mul]
    have hjs_pos : 1 ≤ s * j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hs.ne' hj)
    have hjs_real : (j : ℝ) * (s : ℝ) = ((s * j : ℕ) : ℝ) := by push_cast; ring
    have hconv : (ν.convolutionPower j).real {x} =
        TauCeti.Probability.negativeMultinomialWeightReal ((s * j : ℕ) : ℝ) p₀ p x := by
      rw [convolutionPower_negativeMultinomialMeasure (Nat.cast_nonneg s) hp₀ hp_sum j, hjs_real,
        TauCeti.Probability.negativeMultinomialMeasure_real_singleton
          (Nat.cast_nonneg _) hp₀ hp_sum]
    rw [hconv, TauCeti.Probability.negativeMultinomialWeightReal_of_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hjs_pos))]
    have hgamma_sum : ((s * j : ℕ) : ℝ) + ∑ i, (x i : ℝ) = ((s * j + ∑ i, x i : ℕ) : ℝ) := by
      push_cast
      rfl
    have hpre_j : N ⁻¹' {j} = {ω | N ω = j} := rfl
    rw [hgamma_sum, div_mul_eq_div_div, gamma_nat_div_gamma_nat hjs_pos,
      Real.rpow_natCast, mul_comm s j,
      measureReal_def, Measure.map_apply_of_aemeasurable hN (measurableSet_singleton j),
      hpre_j, ← measureReal_def]
    ring

end JointPgfAndPmf

/-! ### 3. Subset Marginals and Sum-Conditioned Laws (Theorem 3, Items 3, 8, and 9) -/

section SubvectorsAndSums

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

omit [IsProbabilityMeasure P] in
/-- **Theorem 3, Item 3 (compound subvector law)**: any subvector of coordinates along `e : κ ↪ ι`
is a compound negative multinomial vector with parameters
`(s, subNMnSuccessProb, subNMnCellWeights)`. -/
theorem hasLaw_equalCompoundSum_negativeMultinomial_subvector [Fintype ι] [Fintype κ]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (e : κ ↪ ι) :
    HasLaw (fun ω m ↦ equalCompoundSum N Y ω (e m))
      (compoundMeasure (P.map N)
        (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ)
          (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e))) P := by
  let proj : (ι → ℕ) → (κ → ℕ) := fun v m ↦ v (e m)
  have hsub_indep : iIndepFun (fun m ω ↦ proj (Y m ω)) P :=
    hY_indep.comp (fun _ ↦ proj) (fun _ ↦ Measurable.of_discrete)
  have hsub_law : ∀ m, HasLaw (fun ω ↦ proj (Y m ω))
      (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ)
        (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e)) P := fun m ↦ by
    rw [← map_subvector_negativeMultinomialMeasure (Nat.cast_nonneg s) hp₀ hp_sum e]
    exact (HasLaw.mk Measurable.of_discrete.aemeasurable rfl).fun_comp (hY_law m)
  have hN_sub : IndepFun N (fun ω m ↦ proj (Y m ω)) P :=
    hNY.comp measurable_id
      (measurable_pi_iff.mpr fun m ↦
        (Measurable.of_discrete (f := proj)).comp (measurable_pi_apply m))
  refine (hasLaw_equalCompoundSum_of_hasLaw hsub_indep hsub_law ⟨hN, rfl⟩ hN_sub).congr
    (Eventually.of_forall fun ω ↦ ?_)
  ext m
  simp [proj, equalCompoundSum_apply]

/-- **Theorem 3, Item 3 (Eq. (38))**: PGF of any subvector of coordinates along
`e : κ ↪ ι` on `[-1, 1]^κ`. -/
theorem vecPgf_equalCompoundSum_negativeMultinomial_subvector [Fintype ι] [Fintype κ]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (e : κ ↪ ι)
    {z : κ → ℝ} (hz : ∀ m, |z m| ≤ 1) :
    vecPgf (fun ω m ↦ equalCompoundSum N Y ω (e m)) P z =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P
        (subNMnSuccessProb p₀ p e / (1 - ∑ m, (subNMnCellWeights p₀ p e m : ℝ) * z m)) := by
  have hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m ↦ (hY_law m).identDistrib (hY_law 0)
  rw [vecPgf_equalCompoundSum_subvector hN hY_indep hY_ident hNY e hz, HasLaw.vecPgf_eq (hY_law 0),
    vecPgf_negativeMultinomialMeasure_nat s hp₀ hp_sum, subNMn_ratio_eq hp₀ hp_sum e z,
    pgf_mul_const_left]
  intro i
  by_cases hi : i ∈ Set.range e
  · rcases hi with ⟨m, rfl⟩
    rw [embedOnes_apply_emb]
    exact hz m
  · rw [embedOnes_apply_of_notMem e z hi, abs_one]

/-- **Theorem 3, Item 3 (zero atom of a subvector)**: probability that all coordinates in `e`
vanish simultaneously. -/
theorem prob_equalCompoundSum_negativeMultinomial_subvector_eq_zero [Fintype ι] [Fintype κ]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (e : κ ↪ ι) :
    P.real {ω | (fun m ↦ equalCompoundSum N Y ω (e m)) = 0} =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (subNMnSuccessProb p₀ p e) := by
  have hmeas : AEMeasurable (fun ω m ↦ equalCompoundSum N Y ω (e m)) P :=
    (Measurable.of_discrete (f := fun v : ι → ℕ ↦ fun m : κ ↦ v (e m))).comp_aemeasurable
      (aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable)
  rw [← vecPgf_zero hmeas,
    vecPgf_equalCompoundSum_negativeMultinomial_subvector hN hY_indep hY_law hNY hp₀ hp_sum e
      (fun _ ↦ by simp)]
  simp

/-- **Theorem 3, Item 3 (Eq. (39))**: joint PMF of a subvector of coordinates along
`e : κ ↪ ι` at any nonzero count vector `x ≠ 0`. -/
theorem prob_equalCompoundSum_negativeMultinomial_subvector_of_ne_zero [Fintype ι] [Fintype κ]
    {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) (e : κ ↪ ι)
    {x : κ → ℕ} (hx : x ≠ 0) :
    P.real {ω | (fun m ↦ equalCompoundSum N Y ω (e m)) = x} =
      (∏ m, (subNMnCellWeights p₀ p e m : ℝ) ^ x m) *
        ∑' j : ℕ, if j = 0 then 0 else
          (((s * j + ∑ m, x m - 1).factorial : ℝ) /
            ((∏ m, ((x m).factorial : ℝ)) * ((s * j - 1).factorial : ℝ))) *
          (subNMnSuccessProb p₀ p e) ^ (j * s) * P.real {ω | N ω = j} := by
  let proj : (ι → ℕ) → (κ → ℕ) := fun v m ↦ v (e m)
  have hsub_indep : iIndepFun (fun m ω ↦ proj (Y m ω)) P :=
    hY_indep.comp (fun _ ↦ proj) (fun _ ↦ Measurable.of_discrete)
  have hsub_law : ∀ m, HasLaw (fun ω ↦ proj (Y m ω))
      (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ)
        (subNMnSuccessProb p₀ p e) (subNMnCellWeights p₀ p e)) P := fun m ↦ by
    rw [← map_subvector_negativeMultinomialMeasure (Nat.cast_nonneg s) hp₀ hp_sum e]
    exact (HasLaw.mk Measurable.of_discrete.aemeasurable rfl).fun_comp (hY_law m)
  have hN_sub : IndepFun N (fun ω m ↦ proj (Y m ω)) P :=
    hNY.comp measurable_id
      (measurable_pi_iff.mpr fun m ↦
        (Measurable.of_discrete (f := proj)).comp (measurable_pi_apply m))
  have hset : {ω | (fun m ↦ equalCompoundSum N Y ω (e m)) = x} =
      {ω | equalCompoundSum N (fun m ω ↦ proj (Y m ω)) ω = x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, equalCompoundSum_apply, proj]
  rw [hset]
  exact prob_equalCompoundSum_negativeMultinomial_of_ne_zero hN hsub_indep hsub_law hN_sub
    hs (subNMnSuccessProb_pos hp₀ p e) (subNMnSuccessProb_add_sum_cellWeights hp₀ p e) hx

omit [IsProbabilityMeasure P] in
/-- **Theorem 3, Item 8 (law of the total coordinate sum)**: `∑ i, equalCompoundSum N Y · i` is a
compound negative binomial random variable with shape `s` and success probability `p₀`. -/
theorem hasLaw_sum_equalCompoundSum_negativeMultinomial [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1) :
    HasLaw (fun ω ↦ ∑ i, equalCompoundSum N Y ω i)
      (compoundMeasure (P.map N) (TauCeti.Probability.negativeBinomialMeasure (s : ℝ) p₀)) P := by
  let sumFn : (ι → ℕ) → ℕ := fun v ↦ ∑ i, v i
  have hsum_indep : iIndepFun (fun m ω ↦ sumFn (Y m ω)) P :=
    hY_indep.comp (fun _ ↦ sumFn) (fun _ ↦ Measurable.of_discrete)
  have hsum_law : ∀ m, HasLaw (fun ω ↦ sumFn (Y m ω))
      (TauCeti.Probability.negativeBinomialMeasure (s : ℝ) p₀) P := fun m ↦
    (hY_law m).sum_negativeMultinomialMeasure (Nat.cast_nonneg s) hp₀ hp_sum
  have hN_sum : IndepFun N (fun ω m ↦ sumFn (Y m ω)) P :=
    hNY.comp measurable_id
      (measurable_pi_iff.mpr fun m ↦
        (Measurable.of_discrete (f := sumFn)).comp (measurable_pi_apply m))
  refine (hasLaw_equalCompoundSum_of_hasLaw hsum_indep hsum_law ⟨hN, rfl⟩ hN_sum).congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [sumFn]
  simp_rw [equalCompoundSum_eq_sum_range, Finset.sum_apply]
  exact Finset.sum_comm

/-- **Theorem 3, Item 8 (PGF of the total coordinate sum)**: on `[-1, 1]`, the univariate PGF of
`∑ i, equalCompoundSum N Y · i` equals `G_{sN}(p₀ / (1 - (1 - p₀) * z))`. -/
theorem pgf_sum_equalCompoundSum_negativeMultinomial [Fintype ι] {s : ℕ} {p₀ : ℝ} {p : ι → ℝ≥0}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ ∑ i, equalCompoundSum N Y ω i) P z =
      TauCeti.Probability.pgf (fun ω ↦ s * N ω) P (p₀ / (1 - (1 - p₀) * z)) := by
  have hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P := fun m ↦ (hY_law m).identDistrib (hY_law 0)
  rw [pgf_sum_equalCompoundSum hN hY_indep hY_ident hNY hz, HasLaw.vecPgf_eq (hY_law 0),
    vecPgf_negativeMultinomialMeasure_nat s hp₀ hp_sum (fun _ ↦ hz), pgf_mul_const_left,
    ← Finset.sum_mul]
  have hp_total : ∑ i, (p i : ℝ) = 1 - p₀ := by linarith
  rw [hp_total]

/-- **Theorem 3, Item 9**: conditional on `∑ r, equalCompoundSum N Y · r = j` (`1 ≤ j`), each
coordinate `equalCompoundSum N Y · i` follows `binomial j p_cond` with success probability
`p_cond = p i / (1 - p₀)`. -/
theorem map_cond_equalCompoundSum_negativeMultinomial_given_sum [Fintype ι] {s : ℕ} {p₀ : ℝ}
    {p : ι → ℝ≥0} (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ p) P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (hs : 0 < s) (hp₀ : 0 < p₀) (hp_sum : p₀ + ∑ i, (p i : ℝ) = 1)
    (i : ι) {j : ℕ} (hj : 1 ≤ j)
    (hc : P {ω | (∑ r, equalCompoundSum N Y ω r) = j} ≠ 0)
    (p_cond : unitInterval) (hp_cond : (p_cond : ℝ) = (p i : ℝ) / (1 - p₀)) :
    (P[|(fun ω ↦ ∑ r, equalCompoundSum N Y ω r) ← j]).map (fun ω ↦ equalCompoundSum N Y ω i) =
      binomial j p_cond := by
  classical
  have hpi_le : (p i : ℝ) ≤ 1 - p₀ := by
    have hle := Finset.single_le_sum (f := fun r : ι ↦ (p r : ℝ))
      (fun _ _ ↦ (p _).coe_nonneg) (Finset.mem_univ i)
    linarith
  let sumUnit : (ι → ℕ) → (Unit → ℕ) := fun v _ ↦ ∑ r, v r
  have h1_indep : iIndepFun (fun m ω ↦ sumUnit (Y m ω)) P :=
    hY_indep.comp (fun _ ↦ sumUnit) (fun _ ↦ Measurable.of_discrete)
  have hN_1 : IndepFun N (fun ω m ↦ sumUnit (Y m ω)) P :=
    hNY.comp measurable_id
      (measurable_pi_iff.mpr fun m ↦
        (Measurable.of_discrete (f := sumUnit)).comp (measurable_pi_apply m))
  have hset1 : {ω | (∑ r, equalCompoundSum N Y ω r) = j} =
      {ω | equalCompoundSum N (fun m ω ↦ sumUnit (Y m ω)) ω = fun _ ↦ j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, Unique.forall_iff, sumUnit]
    simp_rw [equalCompoundSum_eq_sum_range, Finset.sum_apply]
    rw [Finset.sum_comm]
  have h1mp0_nonneg : 0 ≤ 1 - p₀ := by linarith [(p i).coe_nonneg]
  let qUnit : Unit → ℝ≥0 := fun _ ↦ ⟨1 - p₀, h1mp0_nonneg⟩
  have hqUnit_sum : p₀ + ∑ _u : Unit, (qUnit _u : ℝ) = 1 := by
    simp only [Fintype.sum_unique]
    change p₀ + (1 - p₀) = 1
    ring
  have h1_law : ∀ m, HasLaw (fun ω ↦ sumUnit (Y m ω))
      (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ qUnit) P := fun m ↦ by
    have hagg := (hY_law m).funOnFinite_map_negativeMultinomialMeasure
      (fun _ : ι ↦ ()) (Nat.cast_nonneg s) hp₀ hp_sum
    have hmap_eq : FunOnFinite.map (M := ℝ≥0) (fun _ : ι ↦ ()) p = qUnit := by
      ext ⟨⟩
      rw [FunOnFinite.map_apply_apply, NNReal.coe_sum]
      simp only [Finset.filter_true]
      change (∑ r : ι, (p r : ℝ)) = 1 - p₀
      linarith
    rw [hmap_eq] at hagg
    refine hagg.congr (Eventually.of_forall fun ω ↦ ?_)
    ext ⟨⟩
    simp [sumUnit, FunOnFinite.map_apply_apply]
  have hP_pos : 0 < P.real {ω | (∑ r, equalCompoundSum N Y ω r) = j} :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc)
  have hunit_ne : (fun _ : Unit ↦ j) ≠ 0 := by
    intro h
    have hj0 : j = 0 := congr_fun h ()
    omega
  have h1mp0_pos : 0 < 1 - p₀ := by
    refine h1mp0_nonneg.lt_of_ne' fun h0 ↦ ?_
    have hsum_eq := prob_equalCompoundSum_negativeMultinomial_of_ne_zero hN h1_indep h1_law hN_1
      hs hp₀ hqUnit_sum hunit_ne
    rw [← hset1] at hsum_eq
    simp only [Fintype.prod_unique] at hsum_eq
    change P.real {ω | (∑ r, equalCompoundSum N Y ω r) = j} = (1 - p₀) ^ j * _ at hsum_eq
    rw [h0, zero_pow (by omega : j ≠ 0), zero_mul] at hsum_eq
    linarith
  let f : ι → Fin 2 := fun r ↦ if r = i then 0 else 1
  let q : Fin 2 → ℝ≥0 := FunOnFinite.map (M := ℝ≥0) f p
  have hq0 : (q 0 : ℝ) = (p i : ℝ) := by
    simp only [q, FunOnFinite.map_apply_apply, NNReal.coe_sum, f]
    have hfilt : (Finset.univ.filter fun r : ι ↦ (if r = i then (0 : Fin 2) else 1) = 0) = {i} := by
      ext r
      simp
    rw [hfilt, Finset.sum_singleton]
  have hq1 : (q 1 : ℝ) = 1 - p₀ - (p i : ℝ) := by
    have hsum_split : (∑ r : ι, (p r : ℝ)) = (p i : ℝ) + ∑ r ∈ Finset.univ.erase i, (p r : ℝ) :=
      (Finset.add_sum_erase Finset.univ (fun r ↦ (p r : ℝ)) (Finset.mem_univ i)).symm
    have hq1_eq : (q 1 : ℝ) = ∑ r ∈ Finset.univ.erase i, (p r : ℝ) := by
      simp only [q, FunOnFinite.map_apply_apply, NNReal.coe_sum, f]
      congr 1
      ext r
      simp [eq_comm]
    linarith
  have hq_sum : p₀ + ∑ a : Fin 2, (q a : ℝ) = 1 := by
    rw [Fin.sum_univ_two, hq0, hq1]
    linarith
  let S : ℝ := ∑' n : ℕ, if n = 0 then 0 else
    (((s * n + j - 1).factorial : ℝ) / ((s * n - 1).factorial : ℝ)) *
      p₀ ^ (n * s) * P.real {ω | N ω = n}
  have hj_fact_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hdenom_mass : P.real {ω | (∑ r, equalCompoundSum N Y ω r) = j} =
      (1 - p₀) ^ j / (j.factorial : ℝ) * S := by
    rw [hset1, prob_equalCompoundSum_negativeMultinomial_of_ne_zero hN h1_indep h1_law hN_1
      hs hp₀ hqUnit_sum hunit_ne]
    simp only [Fintype.prod_unique, Fintype.sum_unique]
    change (1 - p₀) ^ j * (∑' n : ℕ, if n = 0 then 0 else
      (((s * n + j - 1).factorial : ℝ) / ((j.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
        p₀ ^ (n * s) * P.real {ω | N ω = n}) = _
    have htsum_div : (∑' n : ℕ, if n = 0 then 0 else
        (((s * n + j - 1).factorial : ℝ) / ((j.factorial : ℝ) * ((s * n - 1).factorial : ℝ))) *
          p₀ ^ (n * s) * P.real {ω | N ω = n}) = S / (j.factorial : ℝ) := by
      rw [← tsum_div_const]
      refine tsum_congr fun n ↦ ?_
      split_ifs <;> ring
    rw [htsum_div]
    ring
  have hS_ne : S ≠ 0 := by
    intro hS0
    rw [hS0, mul_zero] at hdenom_mass
    linarith
  let map2 : (ι → ℕ) → (Fin 2 → ℕ) := FunOnFinite.map (M := ℕ) f
  have h2_indep : iIndepFun (fun m ω ↦ map2 (Y m ω)) P :=
    hY_indep.comp (fun _ ↦ map2) (fun _ ↦ Measurable.of_discrete)
  have h2_law : ∀ m, HasLaw (fun ω ↦ map2 (Y m ω))
      (TauCeti.Probability.negativeMultinomialMeasure (s : ℝ) p₀ q) P := fun m ↦
    (hY_law m).funOnFinite_map_negativeMultinomialMeasure f (Nat.cast_nonneg s) hp₀ hp_sum
  have hN_2 : IndepFun N (fun ω m ↦ map2 (Y m ω)) P :=
    hNY.comp measurable_id
      (measurable_pi_iff.mpr fun m ↦
        (Measurable.of_discrete (f := map2)).comp (measurable_pi_apply m))
  let μ_c := P[|(fun ω ↦ ∑ r, equalCompoundSum N Y ω r) ← j]
  have : IsProbabilityMeasure μ_c := cond_isProbabilityMeasure hc
  have hX_meas : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_law m).aemeasurable
  have hB_null : NullMeasurableSet {ω | (∑ r, equalCompoundSum N Y ω r) = j} P :=
    ((Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∑ r, v r)).comp_aemeasurable
      hX_meas).nullMeasurable (measurableSet_singleton j)
  have hXi_c : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) μ_c := by
    rw [show μ_c = cond P {ω | (∑ r, equalCompoundSum N Y ω r) = j} from rfl,
      ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable hX_meas).restrict.smul_measure _
  have : IsProbabilityMeasure (μ_c.map (fun ω ↦ equalCompoundSum N Y ω i)) :=
    (Measure.isProbabilityMeasure_map_iff hXi_c).mpr inferInstance
  refine Measure.ext_of_singleton fun m ↦ ?_
  refine (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ {m}) (measure_ne_top _ {m})).mp ?_
  rw [← measureReal_def, ← measureReal_def]
  change (μ_c.map (fun ω ↦ equalCompoundSum N Y ω i)).real {m} = (binomial j p_cond).real {m}
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hXi_c (measurableSet_singleton m),
    ← measureReal_def, binomial_real_singleton]
  change (P[|{ω | (∑ r, equalCompoundSum N Y ω r) = j}]).real
    {ω | equalCompoundSum N Y ω i = m} = _
  rw [ProbabilityTheory.cond, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.restrict_apply₀' hB_null,
    ← measureReal_def, ← measureReal_def]
  by_cases hm : m ≤ j
  · let x2 : Fin 2 → ℕ := ![m, j - m]
    have hx2_ne : x2 ≠ 0 := by
      intro h0
      have h00 : m = 0 := congr_fun h0 0
      have h01 : j - m = 0 := congr_fun h0 1
      omega
    have hset2 : {ω | equalCompoundSum N Y ω i = m} ∩
        {ω | (∑ r, equalCompoundSum N Y ω r) = j} =
        {ω | equalCompoundSum N (fun n ω ↦ map2 (Y n ω)) ω = x2} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two,
        x2, Matrix.cons_val_zero, Matrix.cons_val_one,
        equalCompoundSum_eq_sum_range, Finset.sum_apply, map2, FunOnFinite.map_apply_apply, f]
      have hsum_split : (∑ n ∈ Finset.range (N ω), ∑ r : ι, Y n ω r) =
          (∑ n ∈ Finset.range (N ω), Y n ω i) +
            ∑ n ∈ Finset.range (N ω), ∑ r ∈ Finset.univ.erase i, Y n ω r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        exact (Finset.add_sum_erase Finset.univ (fun r ↦ Y n ω r) (Finset.mem_univ i)).symm
      have hsum_zero : (∑ n ∈ Finset.range (N ω),
          ∑ r : ι with (if r = i then (0 : Fin 2) else 1) = 0, Y n ω r) =
          ∑ n ∈ Finset.range (N ω), Y n ω i := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hfilt : (Finset.univ.filter fun r : ι ↦
            (if r = i then (0 : Fin 2) else 1) = 0) = {i} := by
          ext r
          simp
        rw [hfilt, Finset.sum_singleton]
      have hsum_erase : (∑ n ∈ Finset.range (N ω), ∑ r ∈ Finset.univ.erase i, Y n ω r) =
          ∑ n ∈ Finset.range (N ω),
            ∑ r : ι with (if r = i then (0 : Fin 2) else 1) = 1, Y n ω r := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        congr 1
        ext r
        simp [eq_comm]
      rw [Finset.sum_comm, hsum_split, hsum_zero, hsum_erase]
      omega
    rw [hset2, prob_equalCompoundSum_negativeMultinomial_of_ne_zero hN h2_indep h2_law hN_2
      hs hp₀ hq_sum hx2_ne, hdenom_mass]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, x2, Matrix.cons_val_zero, Matrix.cons_val_one,
      hq0, hq1]
    have hadd_m : m + (j - m) = j := Nat.add_sub_of_le hm
    have htsum_div2 : (∑' n : ℕ, if n = 0 then 0 else
        (((s * n + (m + (j - m)) - 1).factorial : ℝ) /
          (((m.factorial : ℝ) * ((j - m).factorial : ℝ)) * ((s * n - 1).factorial : ℝ))) *
        p₀ ^ (n * s) * P.real {ω | N ω = n}) =
        S / ((m.factorial : ℝ) * ((j - m).factorial : ℝ)) := by
      rw [hadd_m, ← tsum_div_const]
      refine tsum_congr fun n ↦ ?_
      split_ifs <;> ring
    rw [htsum_div2, hp_cond]
    have hchoose : (j.choose m : ℝ) * (m.factorial : ℝ) * ((j - m).factorial : ℝ) =
        (j.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hjm_ne : ((j - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j - m).factorial_ne_zero
    have h1_sub : 1 - (p i : ℝ) / (1 - p₀) = (1 - p₀ - (p i : ℝ)) / (1 - p₀) := by
      field_simp [h1mp0_pos.ne']
    rw [h1_sub, div_pow, div_pow]
    field_simp [h1mp0_pos.ne', hm_ne, hjm_ne, hS_ne]
    have hpow : (1 - p₀) ^ m * (1 - p₀) ^ (j - m) = (1 - p₀) ^ j := by
      rw [← pow_add, hadd_m]
    calc ↑j.factorial * ↑(p i) ^ m * (1 - p₀ - ↑(p i)) ^ (j - m) *
          (1 - p₀) ^ m * (1 - p₀) ^ (j - m)
        = ↑j.factorial * ↑(p i) ^ m * (1 - p₀ - ↑(p i)) ^ (j - m) *
          ((1 - p₀) ^ m * (1 - p₀) ^ (j - m)) := by ring
      _ = ↑j.factorial * ↑(p i) ^ m * (1 - p₀ - ↑(p i)) ^ (j - m) * (1 - p₀) ^ j := by
          rw [hpow]
      _ = (1 - p₀) ^ j * ↑(p i) ^ m * (1 - p₀ - ↑(p i)) ^ (j - m) *
          ↑m.factorial * ↑(j - m).factorial * ↑(j.choose m) := by
          rw [← hchoose]; ring
  · have hlt : j < m := Nat.lt_of_not_ge hm
    have hempty : {ω | equalCompoundSum N Y ω i = m} ∩
        {ω | (∑ r, equalCompoundSum N Y ω r) = j} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have hle := Finset.single_le_sum (f := fun r ↦ equalCompoundSum N Y ω r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hempty, measureReal_empty, mul_zero, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_mul, zero_mul]

end SubvectorsAndSums

end Papers.arxiv_1612_02978

end

end
