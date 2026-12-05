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
public import TauCeti.Probability.Distributions.Multinomial.Basic

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# General Generating-Function Properties of Multivariate Compound Random Sums

This module formalizes the generating-function, probability-mass, subset-marginal, coordinate
marginal, bivariate conditional, coordinate-sum, and sum-conditioned identities for multivariate
compound random sums $X_N = \mathbf{1}_{\{N > 0\}} \sum_{m=0}^{N-1} Y_m$ with an equal number of
i.i.d. summands (`arXiv:1612.02978v1`, Section 2), together with probability-space counterexamples
documenting the two statement discrepancies in the printed conditional-distribution displays.

## Main declarations

* `vecPgf_convolutionPower_of_integrable`,
  `vecPgf_convolutionPower`, `vecPgf_compoundMeasure`,
  `vecPgf_equalCompoundSum`: convolution-power and compound PGF composition.
* `prob_equalCompoundSum_eq_zero`,
  `prob_equalCompoundSum_eq_multiSliceDeriv`,
  `prob_equalCompoundSum_eq_tsum_of_ne_zero`: joint PMF formulas.
* `vecPgf_equalCompoundSum_subvector`,
  `prob_equalCompoundSum_subvector_eq_multiSliceDeriv`,
  `pgf_equalCompoundSum_coord`,
  `prob_equalCompoundSum_coord_eq_tsum_of_ne_zero`: subset and coordinate
  marginals.
* `cond_prob_equalCompoundSum_coord`,
  `conditionals_printed_denom_counterexample`,
  `cond_pgf_equalCompoundSum_coord`,
  `cond_integral_equalCompoundSum_coord_eq_derivWithin`: bivariate conditionals.
* `pgf_sum_equalCompoundSum`, `prob_sum_equalCompoundSum`,
  `cond_prob_equalCompoundSum_given_sum`,
  `cond_pgf_equalCompoundSum_given_sum`,
  `cond_pgf_given_sum_printed_choose_counterexample`: total-sum and
  sum-conditioned formulas.

## Source correspondence

* `Pliska2016.tex`, Section 2, Theorem 1, item 1 (Eqs. (3)–(6)):
  `vecPgf_compoundMeasure_of_integrable`, `vecPgf_compoundMeasure`,
  `vecPgf_equalCompoundSum_of_integrable`, `vecPgf_equalCompoundSum`,
  `prob_equalCompoundSum_eq_zero_eq_pgf_vecPgf`, `prob_equalCompoundSum_eq_zero`,
  `prob_equalCompoundSum_eq_multiSliceDeriv`, `prob_equalCompoundSum_eq_tsum_of_ne_zero`,
  `prob_equalCompoundSum_eq_tsum_ident_of_ne_zero`.
* `Pliska2016.tex`, Section 2, Theorem 1, item 2 (Eqs. (7)–(8)):
  `vecPgf_equalCompoundSum_subvector_of_integrable`, `vecPgf_equalCompoundSum_subvector`,
  `prob_equalCompoundSum_subvector_eq_multiSliceDeriv`.
* `Pliska2016.tex`, Section 2, Theorem 1, item 3 (Eqs. (9)–(10), line 152):
  `pgf_equalCompoundSum_coord_of_integrable`, `pgf_equalCompoundSum_coord`,
  `prob_equalCompoundSum_coord_eq_zero`, `prob_equalCompoundSum_coord_eq_tsum_of_ne_zero`.
* `Pliska2016.tex`, Section 2, Theorem 1, item 4 (Eqs. (15)–(17)):
  `cond_prob_equalCompoundSum_coord`, `conditionals_printed_denom_counterexample`,
  `cond_pgf_equalCompoundSum_coord`,
  `cond_integral_equalCompoundSum_coord_eq_derivWithin`,
  `cond_integral_equalCompoundSum_coord_eq_derivWithin_of_integrable`,
  `cond_integral_equalCompoundSum_coord_eq_deriv`.
* `Pliska2016.tex`, Section 2, Theorem 1, item 6 (Eqs. (19)–(20)):
  `pgf_sum_equalCompoundSum_of_integrable`, `pgf_sum_equalCompoundSum`, `prob_sum_equalCompoundSum`.
* `Pliska2016.tex`, Section 2, Theorem 1, item 7 (Eq. (21), lines 214–220):
  `cond_prob_equalCompoundSum_given_sum`, `cond_pgf_equalCompoundSum_given_sum`,
  `cond_pgf_given_sum_printed_choose_counterexample`.

## Formalization notes

1. **`Pliska2016.tex` (`arXiv:1612.02978v1`), Section 2, Eq. (15) (line 175)**:
   the denominator writes $\partial^{x_j} G_N(G_Y(1, \dots, z_j, \dots, 1)) / \partial z_i^{x_i}$
   evaluated at $z_j = 0$, differentiating a function of $z_j$ alone with respect to $z_i^{x_i}$
   instead of $z_j^{x_j}$. Repaired in `cond_prob_equalCompoundSum_coord`;
   counterexample in `conditionals_printed_denom_counterexample`.
2. **`Pliska2016.tex` (`arXiv:1612.02978v1`), Section 2, lines 215–220 (second display of item 7)**:
   the binomial factor $\binom{s}{m}$ is placed outside $\sum_{m=0}^s z_i^m \cdots$, leaving $m$
   unbound outside the sum and omitting the $m$-dependent weight inside. Repaired in
   `cond_pgf_equalCompoundSum_given_sum`; counterexample in
   `cond_pgf_given_sum_printed_choose_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_1612_02978

/-! ### 1. Joint PGF and Joint PMF of Compound Random Sums -/

section JointDistribution

private lemma measureReal_eq_map_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) (b : β) :
    μ.real {ω | f ω = b} = (μ.map f).real {b} := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hf (measurableSet_singleton b)]
  rfl

private lemma eventuallyEq_nhds_zero_of_abs_le_one {f g : ℝ → ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → f t = g t) : f =ᶠ[𝓝 0] g :=
  Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    fun t ht ↦ h t (abs_lt.mpr ht).le

private lemma prob_eq_multiSliceDeriv_of_eq_on_cube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} {X : Ω → Fin k → ℕ} (hX : AEMeasurable X μ)
    {G : (Fin k → ℝ) → ℝ} (hG : ∀ z : Fin k → ℝ, (∀ i, |z i| ≤ 1) → vecPgf X μ z = G z)
    (x : Fin k → ℕ) :
    μ.real {ω | X ω = x} = multiSliceDeriv x G 0 / ∏ i : Fin k, ((x i).factorial : ℝ) := by
  have hnhds : (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1) ∈ 𝓝 (0 : Fin k → ℝ) :=
    set_pi_mem_nhds Set.finite_univ fun _ _ ↦
      Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  have hev : vecPgf X μ =ᶠ[𝓝 0] G := Filter.eventuallyEq_of_mem hnhds fun z hz ↦
    hG z fun i ↦ (abs_lt.mpr (hz i (Set.mem_univ i))).le
  have hprod_ne : (∏ i : Fin k, ((x i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (x i).factorial_ne_zero
  rw [← eventuallyEq_multiSliceDeriv hev x, multiSliceDeriv_vecPgf_zero hX x,
    mul_div_cancel_left₀ _ hprod_ne]

private lemma norm_prod_pow_eq {ι : Type*} [Fintype ι] (z : ι → ℝ) (v : ι → ℕ) :
    ‖∏ i : ι, z i ^ v i‖ = ∏ i : ι, |z i| ^ v i := by
  rw [Real.norm_eq_abs, Finset.abs_prod]; exact Finset.prod_congr rfl fun i _ ↦ abs_pow (z i) (v i)

private lemma integrable_prod_pow_convolutionPower {ι : Type*} [Fintype ι] (ν : Measure (ι → ℕ))
    {z : ι → ℝ} (hz : Integrable (fun v : ι → ℕ ↦ ∏ i : ι, |z i| ^ v i) ν) (n : ℕ) :
    Integrable (fun v : ι → ℕ ↦ ∏ i : ι, z i ^ v i) (ν.convolutionPower n) := by
  have hz_int : Integrable (fun v : ι → ℕ ↦ ∏ i : ι, z i ^ v i) ν :=
    hz.mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ (norm_prod_pow_eq z v).le)
  induction n with
  | zero => rw [Measure.convolutionPower_zero]; exact integrable_dirac (by simp)
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable]
    refine (ih.mul_prod hz_int).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (pow_add (z i) (p.1 i) (p.2 i)).symm

/-- For an `SFinite` law `ν` on `ι → ℕ` and `z : ι → ℝ` whose absolute monomial
`x ↦ ∏ i, |z i| ^ x i` is `ν`-integrable, `vecPgf id (ν.convolutionPower n) z` equals
`vecPgf id ν z ^ n`. -/
theorem vecPgf_convolutionPower_of_integrable {ι : Type*} [Fintype ι] (ν : Measure (ι → ℕ))
    [SFinite ν] {z : ι → ℝ} (hz : Integrable (fun x : ι → ℕ ↦ ∏ i : ι, |z i| ^ x i) ν) (n : ℕ) :
    vecPgf id (ν.convolutionPower n) z = vecPgf id ν z ^ n := by
  have hdef : ∀ μ' : Measure (ι → ℕ), (∫ a : ι → ℕ, ∏ i : ι, z i ^ a i ∂μ') = vecPgf id μ' z :=
    fun μ' ↦ (vecPgf_def id μ' z).symm
  induction n with
  | zero => rw [Measure.convolutionPower_zero, vecPgf_def, integral_dirac]; simp
  | succ n ih =>
    have hconv_int := integrable_prod_pow_convolutionPower ν hz (n + 1)
    rw [Measure.convolutionPower_succ] at hconv_int ⊢
    rw [← hdef (ν.convolutionPower n ∗ ν), integral_conv hconv_int]
    have hmul : ∀ u v : ι → ℕ,
        (∏ i : ι, z i ^ (u + v) i) = (∏ i : ι, z i ^ u i) * ∏ i : ι, z i ^ v i := fun u v ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ pow_add (z i) (u i) (v i)
    simp_rw [hmul, integral_const_mul]
    rw [integral_mul_const, hdef (ν.convolutionPower n), hdef ν, ih, pow_succ]

/-- On `[-1, 1]^ι`, `vecPgf id (ν.convolutionPower n) z = vecPgf id ν z ^ n` for any probability
measure `ν`. -/
theorem vecPgf_convolutionPower {ι : Type*} [Fintype ι] (ν : Measure (ι → ℕ))
    [IsProbabilityMeasure ν] (n : ℕ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf id (ν.convolutionPower n) z = vecPgf id ν z ^ n :=
  vecPgf_convolutionPower_of_integrable ν
    (integrable_prod_pow_of_abs_le_one aemeasurable_id fun i ↦ by simpa using hz i) n

/-- **Multivariate PGF of a compound mixture law** under explicit integrability. -/
theorem vecPgf_compoundMeasure_of_integrable {ι : Type*} [Fintype ι] (ρ : Measure ℕ)
    (ν : Measure (ι → ℕ)) [SFinite ν] {z : ι → ℝ}
    (hz : Integrable (fun x : ι → ℕ ↦ ∏ i : ι, |z i| ^ x i) ν)
    (hρ : Integrable (fun n : ℕ ↦ vecPgf id ν (fun i ↦ |z i|) ^ n) ρ) :
    vecPgf id (compoundMeasure ρ ν) z = TauCeti.Probability.pgf id ρ (vecPgf id ν z) := by
  have hz_abs : Integrable (fun x : ι → ℕ ↦ ∏ i : ι, abs (|z i|) ^ x i) ν := by
    simpa only [abs_abs] using hz
  have hbind_int : Integrable (fun x : ι → ℕ ↦ ∏ i : ι, z i ^ x i) (ρ.bind ν.convolutionPower) := by
    rw [Measure.integrable_bind_iff Measurable.of_discrete
      Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (integrable_prod_pow_convolutionPower ν hz),
      hρ.congr (Eventually.of_forall fun n ↦ ?_)⟩
    dsimp only; rw [← vecPgf_convolutionPower_of_integrable ν hz_abs n, vecPgf_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (norm_prod_pow_eq z x).symm)
  rw [compoundMeasure_def, vecPgf_def]; simp only [id_eq]
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hbind_int,
    TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
  dsimp only [id_eq]; rw [← vecPgf_convolutionPower_of_integrable ν hz n, vecPgf_def]; rfl

/-- **Multivariate PGF of a compound mixture law on `[-1, 1]^ι`**. -/
theorem vecPgf_compoundMeasure {ι : Type*} [Fintype ι] (ρ : Measure ℕ) (ν : Measure (ι → ℕ))
    [IsFiniteMeasure ρ] [IsProbabilityMeasure ν] {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf id (compoundMeasure ρ ν) z = TauCeti.Probability.pgf id ρ (vecPgf id ν z) := by
  have hz_abs : ∀ i : ι, abs (|z i|) ≤ 1 := fun i ↦ by simpa only [abs_abs] using hz i
  exact vecPgf_compoundMeasure_of_integrable ρ ν
    (integrable_prod_pow_of_abs_le_one aemeasurable_id hz_abs)
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id (abs_vecPgf_le_one id hz_abs))

section RandomSumJoint

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

/-- **Joint PGF composition formula** for `equalCompoundSum N Y` under explicit integrability. -/
theorem vecPgf_equalCompoundSum_of_integrable [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {z : ι → ℝ}
    (hY_int : Integrable (fun ω ↦ ∏ i : ι, |z i| ^ Y 0 ω i) P)
    (hN_int : Integrable (fun ω ↦ vecPgf (Y 0) P (fun i ↦ |z i|) ^ N ω) P) :
    vecPgf (equalCompoundSum N Y) P z = TauCeti.Probability.pgf N P (vecPgf (Y 0) P z) := by
  have hY0 : AEMeasurable (Y 0) P := (hY_ident 0).aemeasurable_fst
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff hY0).mpr inferInstance
  have hz_ν : Integrable (fun x : ι → ℕ ↦ ∏ i : ι, |z i| ^ x i) (P.map (Y 0)) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hY0).mpr hY_int
  have hρ_int : Integrable (fun n : ℕ ↦ vecPgf id (P.map (Y 0)) (fun i ↦ |z i|) ^ n) (P.map N) := by
    rw [vecPgf_map hY0]
    exact (integrable_map_measure (measurable_id.const_pow _).aestronglyMeasurable hN).mpr hN_int
  rw [HasLaw.vecPgf_eq (hasLaw_equalCompoundSum hN hY_indep hY_ident hNY),
    vecPgf_compoundMeasure_of_integrable (P.map N) (P.map (Y 0)) hz_ν hρ_int,
    vecPgf_map hY0, TauCeti.Probability.pgf_map hN]

/-- **Joint PGF composition formula on `[-1, 1]^ι`**. -/
theorem vecPgf_equalCompoundSum [Fintype ι] (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    vecPgf (equalCompoundSum N Y) P z = TauCeti.Probability.pgf N P (vecPgf (Y 0) P z) := by
  have hY0 : AEMeasurable (Y 0) P := (hY_ident 0).aemeasurable_fst
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff hY0).mpr inferInstance
  rw [HasLaw.vecPgf_eq (hasLaw_equalCompoundSum hN hY_indep hY_ident hNY),
    vecPgf_compoundMeasure (P.map N) (P.map (Y 0)) hz,
    vecPgf_map hY0, TauCeti.Probability.pgf_map hN]

/-- Evaluating the joint mass of `equalCompoundSum N Y` at `0` yields
`TauCeti.Probability.pgf N P (vecPgf (Y 0) P 0)`. -/
theorem prob_equalCompoundSum_eq_zero_eq_pgf_vecPgf [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) :
    P.real {ω | equalCompoundSum N Y ω = 0} = TauCeti.Probability.pgf N P (vecPgf (Y 0) P 0) := by
  rw [← vecPgf_zero (aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst)]
  exact vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun _ ↦ by simp

/-- Evaluating the joint mass of `equalCompoundSum N Y` at `0` yields
`TauCeti.Probability.pgf N P (P.real {ω | Y 0 ω = 0})`. -/
theorem prob_equalCompoundSum_eq_zero [Finite ι] (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P) :
    P.real {ω | equalCompoundSum N Y ω = 0} =
      TauCeti.Probability.pgf N P (P.real {ω | Y 0 ω = 0}) := by
  cases nonempty_fintype ι
  rw [prob_equalCompoundSum_eq_zero_eq_pgf_vecPgf hN hY_indep hY_ident hNY,
    vecPgf_zero (hY_ident 0).aemeasurable_fst]

/-- **Joint PMF via mixed partial derivatives at `0`** on `Fin k → ℕ`. -/
theorem prob_equalCompoundSum_eq_multiSliceDeriv {k : ℕ} {Y : ℕ → Ω → Fin k → ℕ}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (x : Fin k → ℕ) :
    P.real {ω | equalCompoundSum N Y ω = x} =
      multiSliceDeriv x (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P z)) 0 /
        ∏ i : Fin k, ((x i).factorial : ℝ) :=
  prob_eq_multiSliceDeriv_of_eq_on_cube
    (aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst)
    (fun _ hz ↦ vecPgf_equalCompoundSum hN hY_indep hY_ident hNY hz) x

private lemma measureReal_finset_eq_sum {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (T : Finset α) :
    μ.real (T : Set α) = ∑ a ∈ T, μ.real {a} := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      measureReal_union (Set.disjoint_singleton_left.mpr ha) s.measurableSet,
      Finset.sum_insert ha, ih]

private lemma convolutionPower_real_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℕ)) [IsProbabilityMeasure ν] (m : ℕ) (x : ι → ℕ) :
    (ν.convolutionPower m).real {x} =
      ∑ M ∈ Fintype.piFinset (fun r : ι ↦ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (x r)),
        ∏ s : Fin m, ν.real {fun r ↦ M r s} := by
  let S := Fintype.piFinset (fun r : ι ↦ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (x r))
  let tr : (ι → Fin m → ℕ) ↪ (Fin m → ι → ℕ) :=
    ⟨fun M s r ↦ M r s, fun M₁ M₂ h ↦ funext fun r ↦ funext fun s ↦ congr_fun (congr_fun h s) r⟩
  have htr_apply : ∀ (M : ι → Fin m → ℕ) (s : Fin m) (r : ι), tr M s r = M r s := fun _ _ _ ↦ rfl
  rw [← (ν.hasLaw_sum_pi_convolutionPower m).map_eq,
    ← measureReal_eq_map_singleton Measurable.of_discrete.aemeasurable x]
  have hpre :
      {V : Fin m → ι → ℕ | (∑ s : Fin m, V s) = x} = ((S.map tr : Finset _) : Set _) := by
    ext V
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, S, Fintype.mem_piFinset,
      Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    refine ⟨fun hV ↦ ⟨fun r s ↦ V s r, fun r ↦ by simpa [Finset.sum_apply] using congr_fun hV r,
      rfl⟩, ?_⟩
    rintro ⟨M, hM, rfl⟩; ext r; simp_rw [Finset.sum_apply, htr_apply]; exact hM r
  rw [hpre, measureReal_finset_eq_sum (Measure.pi fun _ : Fin m ↦ ν) (S.map tr), Finset.sum_map]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hsing :
      ({tr M} : Set (Fin m → ι → ℕ)) = Set.pi Set.univ fun s : Fin m ↦ {fun r ↦ M r s} := by
    ext V; simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const, funext_iff,
      htr_apply]
  rw [measureReal_def, hsing, Measure.pi_pi, ENNReal.toReal_prod]; rfl

/-- **Law-of-total-probability series for `equalCompoundSum N Y` in terms of `Y 0`** (`x ≠ 0`). -/
theorem prob_equalCompoundSum_eq_tsum_ident_of_ne_zero [Fintype ι] [DecidableEq ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {x : ι → ℕ} (hx : x ≠ 0) :
    P.real {ω | equalCompoundSum N Y ω = x} =
      ∑' n : ℕ, P.real {ω | N ω = n + 1} *
        ∑ M ∈ Fintype.piFinset
            (fun r : ι ↦ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) (x r)),
          ∏ s : Fin (n + 1), P.real {ω | Y 0 ω = fun r ↦ M r s} := by
  have hY0 : AEMeasurable (Y 0) P := (hY_ident 0).aemeasurable_fst
  let ρ : Measure ℕ := P.map N
  let ν : Measure (ι → ℕ) := P.map (Y 0)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hN).mpr inferInstance
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY0).mpr inferInstance
  have hlaw := hasLaw_equalCompoundSum hN hY_indep hY_ident hNY
  rw [measureReal_eq_map_singleton hlaw.aemeasurable x, hlaw.map_eq, compoundMeasure_def,
    Measure.bind_apply_real Measurable.of_discrete.aemeasurable (measurableSet_singleton x)
      (Eventually.of_forall fun n ↦ measure_ne_top (ν.convolutionPower n) {x})]
  have hint : Integrable (fun n : ℕ ↦ (ν.convolutionPower n).real {x}) ρ :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_countable hint]
  have hρ_sum : Summable (fun n : ℕ ↦ ρ.real {n}) := by
    simpa only [one_pow, mul_one] using
      (TauCeti.Probability.hasSum_pgf ρ (t := 1) (by norm_num)).summable
  have hsum : Summable (fun n : ℕ ↦ ρ.real {n} • (ν.convolutionPower n).real {x}) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hρ_sum
  rw [hsum.tsum_eq_zero_add]
  have hzero : ρ.real {0} • (ν.convolutionPower 0).real {x} = 0 := by
    simp [Measure.convolutionPower_zero, measureReal_def, hx.symm]
  rw [hzero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, convolutionPower_real_singleton ν (n + 1) x,
    ← measureReal_eq_map_singleton hN (n + 1)]
  exact congrArg (P.real {ω | N ω = n + 1} * ·)
    (Finset.sum_congr rfl fun M _ ↦ Finset.prod_congr rfl fun s _ ↦
      (measureReal_eq_map_singleton hY0 _).symm)

/-- **Law-of-total-probability series for `equalCompoundSum N Y`** (`x ≠ 0`). -/
theorem prob_equalCompoundSum_eq_tsum_of_ne_zero [Fintype ι] [DecidableEq ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {x : ι → ℕ} (hx : x ≠ 0) :
    P.real {ω | equalCompoundSum N Y ω = x} =
      ∑' n : ℕ, P.real {ω | N ω = n + 1} *
        ∑ M ∈ Fintype.piFinset
            (fun r : ι ↦ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) (x r)),
          ∏ s : Fin (n + 1), P.real {ω | Y s ω = fun r ↦ M r s} := by
  rw [prob_equalCompoundSum_eq_tsum_ident_of_ne_zero hN hY_indep hY_ident hNY hx]
  refine tsum_congr fun n ↦ congrArg (P.real {ω | N ω = n + 1} * ·)
    (Finset.sum_congr rfl fun M _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_)
  rw [measureReal_eq_map_singleton (hY_ident 0).aemeasurable_fst,
    measureReal_eq_map_singleton (hY_ident s).aemeasurable_fst, (hY_ident s).map_eq]

end RandomSumJoint

end JointDistribution

/-! ### 2. Subsets of Coordinates -/

section Subvectors

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

private lemma abs_embedOnes_eq (e : κ ↪ ι) (z : κ → ℝ) :
    (fun j : ι ↦ |embedOnes e z j|) = embedOnes e (fun m : κ ↦ |z m|) := by
  ext j; by_cases hj : j ∈ Set.range e
  · rcases hj with ⟨m, rfl⟩; simp
  · rw [embedOnes_apply_of_notMem e z hj, embedOnes_apply_of_notMem e _ hj, abs_one]

private lemma prod_abs_embedOnes_pow [Fintype κ] [Fintype ι] (e : κ ↪ ι) (z : κ → ℝ) (v : ι → ℕ) :
    (∏ j : ι, |embedOnes e z j| ^ v j) = ∏ m : κ, |z m| ^ v (e m) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.prod_map]; exact Finset.prod_congr rfl fun m _ ↦ by rw [embedOnes_apply_emb]
  · intro j _ hj
    exact by simp [embedOnes_apply_of_notMem e z
      (fun ⟨m, hm⟩ ↦ hj (Finset.mem_map.mpr ⟨m, Finset.mem_univ m, hm⟩))]

/-- **Subvector PGF of `equalCompoundSum N Y`** under explicit integrability along `e : κ ↪ ι`. -/
theorem vecPgf_equalCompoundSum_subvector_of_integrable [Fintype κ] [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (e : κ ↪ ι) {z : κ → ℝ} (hY_int : Integrable (fun ω ↦ ∏ m : κ, |z m| ^ Y 0 ω (e m)) P)
    (hN_int : Integrable (fun ω ↦ vecPgf (Y 0) P (embedOnes e (fun m ↦ |z m|)) ^ N ω) P) :
    vecPgf (fun ω m ↦ equalCompoundSum N Y ω (e m)) P z =
      TauCeti.Probability.pgf N P (vecPgf (Y 0) P (embedOnes e z)) := by
  rw [← vecPgf_embedOnes (equalCompoundSum N Y) P e z]
  refine vecPgf_equalCompoundSum_of_integrable hN hY_indep hY_ident hNY ?_ ?_
  · exact hY_int.congr (Eventually.of_forall fun ω ↦ (prod_abs_embedOnes_pow e z (Y 0 ω)).symm)
  · rwa [abs_embedOnes_eq]

/-- **Subvector PGF of `equalCompoundSum N Y` on `[-1, 1]^κ`** along `e : κ ↪ ι`. -/
theorem vecPgf_equalCompoundSum_subvector [Fintype κ] [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (e : κ ↪ ι) {z : κ → ℝ} (hz : ∀ m, |z m| ≤ 1) :
    vecPgf (fun ω m ↦ equalCompoundSum N Y ω (e m)) P z =
      TauCeti.Probability.pgf N P (vecPgf (Y 0) P (embedOnes e z)) := by
  rw [← vecPgf_embedOnes (equalCompoundSum N Y) P e z]
  refine vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun j ↦ ?_
  by_cases hj : j ∈ Set.range e
  · rcases hj with ⟨m, rfl⟩; simpa only [embedOnes_apply_emb] using hz m
  · simp [embedOnes_apply_of_notMem e z hj]

/-- **Subvector PMF via mixed partial derivatives at `0`** for `e : Fin r ↪ ι`. -/
theorem prob_equalCompoundSum_subvector_eq_multiSliceDeriv {r : ℕ} [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (e : Fin r ↪ ι) (x : Fin r → ℕ) :
    P.real {ω | (fun m ↦ equalCompoundSum N Y ω (e m)) = x} =
      multiSliceDeriv x (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (embedOnes e z))) 0 /
        ∏ m : Fin r, ((x m).factorial : ℝ) :=
  prob_eq_multiSliceDeriv_of_eq_on_cube
    ((measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (e m)).comp_aemeasurable
      (aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst))
    (fun _ hz ↦ vecPgf_equalCompoundSum_subvector hN hY_indep hY_ident hNY e hz) x

end Subvectors

/-! ### 3. Univariate Coordinate Marginals -/

section CoordinateMarginals

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

private lemma abs_singleOnes_eq (i : ι) (zi : ℝ) :
    (fun r : ι ↦ |singleOnes i zi r|) = singleOnes i |zi| := by
  ext r; by_cases hri : r = i
  · subst hri; simp
  · rw [singleOnes_of_ne hri, singleOnes_of_ne hri, abs_one]

/-- **Univariate coordinate PGF of `equalCompoundSum N Y`** under explicit integrability. -/
theorem pgf_equalCompoundSum_coord_of_integrable [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) {zi : ℝ}
    (hYi_int : Integrable (fun ω ↦ |zi| ^ Y 0 ω i) P)
    (hN_int : Integrable (fun ω ↦ vecPgf (Y 0) P (singleOnes i |zi|) ^ N ω) P) :
    TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i) P zi =
      TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes i zi)) := by
  rw [← vecPgf_singleOnes_eq_pgf (equalCompoundSum N Y) P i zi]
  refine vecPgf_equalCompoundSum_of_integrable hN hY_indep hY_ident hNY ?_ ?_
  · refine hYi_int.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Finset.prod_eq_single i]
    · simp
    · intro r _ hri; simp [singleOnes_of_ne hri]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rwa [abs_singleOnes_eq]

/-- **Univariate coordinate PGF of `equalCompoundSum N Y` on `[-1, 1]`** via `singleOnes i zi`. -/
theorem pgf_equalCompoundSum_coord [Fintype ι] (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (i : ι) {zi : ℝ} (hzi : |zi| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i) P zi =
      TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes i zi)) := by
  rw [← vecPgf_singleOnes_eq_pgf (equalCompoundSum N Y) P i zi]
  refine vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun r ↦ ?_
  by_cases hri : r = i
  · subst hri; simpa using hzi
  · simp [singleOnes_of_ne hri]

omit [IsProbabilityMeasure P] in
private lemma coord_unit_iid (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (i : ι) :
    iIndepFun (fun m ω (_ : Unit) ↦ Y m ω i) P ∧
      (∀ m, IdentDistrib (fun ω (_ : Unit) ↦ Y m ω i) (fun ω (_ : Unit) ↦ Y 0 ω i) P P) ∧
      IndepFun N (fun ω m (_ : Unit) ↦ Y m ω i) P := by
  have hproj : Measurable (fun v : ι → ℕ ↦ fun _ : Unit ↦ v i) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply i
  exact ⟨hY_indep.comp (fun _ v _ ↦ v i) (fun _ ↦ hproj), fun m ↦ (hY_ident m).comp hproj,
    hNY.comp measurable_id (measurable_pi_iff.mpr fun m ↦ hproj.comp (measurable_pi_apply m))⟩

/-- Point mass at `0` of coordinate `equalCompoundSum N Y · i`. -/
theorem prob_equalCompoundSum_coord_eq_zero (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (i : ι) :
    P.real {ω | equalCompoundSum N Y ω i = 0} =
      TauCeti.Probability.pgf N P (P.real {ω | Y 0 ω i = 0}) := by
  obtain ⟨hYu_indep, hYu_ident, hNYu⟩ := coord_unit_iid hY_indep hY_ident hNY i
  have hsetX : {ω | equalCompoundSum N Y ω i = 0} =
      {ω | equalCompoundSum N (fun m ω (_ : Unit) ↦ Y m ω i) ω = 0} := by
    ext ω; simp [funext_iff, equalCompoundSum_apply]
  have hsetY : {ω | Y 0 ω i = 0} = {ω | (fun _ : Unit ↦ Y 0 ω i) = 0} := by
    ext ω; simp [funext_iff]
  rw [hsetX, hsetY]; exact prob_equalCompoundSum_eq_zero hN hYu_indep hYu_ident hNYu

/-- **Univariate coordinate PMF series for `xi ≠ 0`**. -/
theorem prob_equalCompoundSum_coord_eq_tsum_of_ne_zero (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) {xi : ℕ} (hxi : xi ≠ 0) :
    P.real {ω | equalCompoundSum N Y ω i = xi} =
      ∑' n : ℕ, P.real {ω | N ω = n + 1} *
        ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n + 1))) xi,
          ∏ s : Fin (n + 1), P.real {ω | Y 0 ω i = j s} := by
  obtain ⟨hYu_indep, hYu_ident, hNYu⟩ := coord_unit_iid hY_indep hY_ident hNY i
  have hx_ne : (fun _ : Unit ↦ xi) ≠ 0 := fun h ↦ hxi (congr_fun h ())
  have hsetX : {ω | equalCompoundSum N Y ω i = xi} =
      {ω | equalCompoundSum N (fun m ω (_ : Unit) ↦ Y m ω i) ω = fun _ : Unit ↦ xi} := by
    ext ω; simp [funext_iff, equalCompoundSum_apply]
  rw [hsetX, prob_equalCompoundSum_eq_tsum_ident_of_ne_zero hN hYu_indep hYu_ident hNYu hx_ne]
  refine tsum_congr fun n ↦ congrArg (P.real {ω | N ω = n + 1} * ·) ?_
  refine Finset.sum_bij (fun M _ ↦ M ()) (fun M hM ↦ (Fintype.mem_piFinset.mp hM) ())
    (fun M₁ _ M₂ _ h ↦ by ext ⟨⟩ s; exact congr_fun h s)
    (fun j hj ↦ ⟨fun _ ↦ j, Fintype.mem_piFinset.mpr fun _ ↦ hj, rfl⟩) fun M _ ↦ ?_
  refine Finset.prod_congr rfl fun s _ ↦ ?_; congr 1; ext ω; simp [funext_iff, Unique.forall_iff]

end CoordinateMarginals

/-! ### Private Product-Space & Quartic-Derivative Helpers for Counterexamples -/

section CounterexampleHelpers

private lemma iIndepFun_snd_infinitePi {α : Type*} [MeasurableSpace α] (ρ : Measure ℕ)
    (ν : Measure α) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    iIndepFun (fun (m : ℕ) (ω : ℕ × (ℕ → α)) ↦ ω.2 m)
      (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) := by
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ ν
  have h_inf : iIndepFun (fun (m : ℕ) (seq : ℕ → α) ↦ seq m) μ_inf :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hsnd := measurePreserving_snd (μ := ρ) (ν := μ_inf)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h_inf ⊢
  intro s sets hsets
  have hpre_inter : (⋂ m ∈ s, (fun ω : ℕ × (ℕ → α) ↦ ω.2 m) ⁻¹' sets m) =
      Prod.snd ⁻¹' (⋂ m ∈ s, (fun seq : ℕ → α ↦ seq m) ⁻¹' sets m) := by ext ω; simp
  have hmeas_inter : MeasurableSet (⋂ m ∈ s, (fun seq : ℕ → α ↦ seq m) ⁻¹' sets m) :=
    MeasurableSet.biInter s.countable_toSet fun m hm ↦ (measurable_pi_apply m) (hsets m hm)
  rw [hpre_inter, hsnd.measure_preimage hmeas_inter.nullMeasurableSet, h_inf s hsets]
  exact Finset.prod_congr rfl fun m hm ↦
    (hsnd.measure_preimage ((measurable_pi_apply m) (hsets m hm)).nullMeasurableSet).symm

/-- The multivariate PGF of `TauCeti.Probability.multinomialMeasure n w`. -/
theorem vecPgf_multinomialMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (w : Convexity.StdSimplex ℝ≥0 ι) (z : ι → ℝ) :
    vecPgf id (TauCeti.Probability.multinomialMeasure n w) z =
      (∑ r : ι, (w.weights r : ℝ) * z r) ^ n := by
  classical
  rw [vecPgf_def, TauCeti.Probability.integral_multinomialMeasure]
  simp only [id_eq, smul_eq_mul, TauCeti.Probability.multinomialWeightReal_def]
  rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun r : ι ↦ (w.weights r : ℝ) * z r) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg ((Nat.multinomial Finset.univ k : ℝ) * ·)
    (Finset.prod_congr rfl fun r _ ↦ (mul_pow _ _ _).symm)

private def pHalfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private def wHalfFin2 : Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ 1 / 2
  nonneg _ := by simp
  total := by rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simp

private lemma wHalfFin2_weights (r : Fin 2) : (wHalfFin2.weights r : ℝ) = 1 / 2 := by
  change ((Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)) r : ℝ) = 1 / 2; simp

private abbrev BinMultinomialSpace : Type := ℕ × (ℕ → Fin 2 → ℕ)

private def binMultinomialMeasure (s : ℕ) : Measure BinMultinomialSpace :=
  (binomial 2 pHalfUnit).prod
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure s wHalfFin2)

private instance isProbabilityMeasure_binMultinomialMeasure (s : ℕ) :
    IsProbabilityMeasure (binMultinomialMeasure s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure s wHalfFin2) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s wHalfFin2
  dsimp [binMultinomialMeasure]; infer_instance

private lemma binMultinomial_props (s : ℕ) :
    let P := binMultinomialMeasure s
    let N : BinMultinomialSpace → ℕ := Prod.fst
    let Y : ℕ → BinMultinomialSpace → Fin 2 → ℕ := fun m ω ↦ ω.2 m
    AEMeasurable N P ∧ iIndepFun Y P ∧ (∀ m, IdentDistrib (Y m) (Y 0) P P) ∧
      IndepFun N (fun ω m ↦ Y m ω) P ∧ P {ω | N ω = 0} ≠ 0 ∧ P {ω | N ω = 2} ≠ 0 ∧
      (∀ t : ℝ, TauCeti.Probability.pgf N P t = ((1 + t) / 2) ^ 2) ∧
      (∀ z : Fin 2 → ℝ, vecPgf (Y 0) P z = ((z 0 + z 1) / 2) ^ s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure s wHalfFin2) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure s wHalfFin2
  let ρ := binomial 2 pHalfUnit
  let ν := TauCeti.Probability.multinomialMeasure s wHalfFin2
  let P := binMultinomialMeasure s
  let Y : ℕ → BinMultinomialSpace → Fin 2 → ℕ := fun m ω ↦ ω.2 m
  have hN_law : HasLaw Prod.fst ρ P := (measurePreserving_fst (μ := ρ) (ν := _)).hasLaw
  have hY_law : ∀ m, HasLaw (Y m) ν P := fun m ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) m).comp
      (measurePreserving_snd (μ := ρ) (ν := _))).hasLaw
  have hN_atom : ∀ {k : ℕ}, ρ.real {k} ≠ 0 → P {ω | ω.1 = k} ≠ 0 := fun {k} hk ↦ by
    refine (measureReal_ne_zero_iff (measure_ne_top P _)).mp ?_
    rwa [measureReal_eq_map_singleton measurable_fst.aemeasurable k, hN_law.map_eq]
  refine ⟨measurable_fst.aemeasurable, iIndepFun_snd_infinitePi ρ ν,
    fun m ↦ ⟨(hY_law m).aemeasurable, (hY_law 0).aemeasurable,
      (hY_law m).map_eq.trans (hY_law 0).map_eq.symm⟩,
    indepFun_prod measurable_id measurable_id,
    hN_atom (by rw [binomial_real_zero]; norm_num [pHalfUnit]),
    hN_atom (by rw [binomial_real_self]; norm_num [pHalfUnit]), fun t ↦ ?_, fun z ↦ ?_⟩
  · rw [TauCeti.Probability.HasLaw.pgf_eq hN_law, TauCeti.Probability.pgf_binomial]
    dsimp [pHalfUnit]; ring
  · rw [HasLaw.vecPgf_eq (hY_law 0), vecPgf_multinomialMeasure, Fin.sum_univ_two,
      wHalfFin2_weights, wHalfFin2_weights]; ring

private lemma deriv_quartic (a b c d e x : ℝ) :
    deriv (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) x =
      b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3 := by
  have hd : HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4)
      (b + 2 * c * x + 3 * d * x ^ 2 + 4 * e * x ^ 3) x := by
    convert ((((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
      ((hasDerivAt_pow 2 x).const_mul c)).add ((hasDerivAt_pow 3 x).const_mul d)).add
      ((hasDerivAt_pow 4 x).const_mul e) using 1
    · ext t; simp only [Pi.add_apply, id_eq]
    · push_cast; ring
  exact hd.deriv

private lemma iteratedDeriv_one_quartic_zero (a b c d e : ℝ) :
    iteratedDeriv 1 (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) 0 = b := by
  rw [iteratedDeriv_one, deriv_quartic]; ring

private lemma iteratedDeriv_two_quartic_zero (a b c d e : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) 0 = 2 * c := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun t : ℝ ↦ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) =
      fun x : ℝ ↦ b + (2 * c) * x + (3 * d) * x ^ 2 + (4 * e) * x ^ 3 + 0 * x ^ 4 := by
    ext x; rw [deriv_quartic]; ring
  rw [heq, deriv_quartic]; ring

end CounterexampleHelpers

/-! ### 4. Bivariate Conditional Distributions, PGF, Expectation, and Eq. (15) Counterexample -/

section BivariateConditionals

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

omit [IsProbabilityMeasure P] in
private lemma cond_real_eq_div {A B : Set Ω} (hB : NullMeasurableSet B P) :
    (P[|B]).real A = P.real (A ∩ B) / P.real B := by
  rw [ProbabilityTheory.cond, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.restrict_apply₀' hB,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma iteratedDeriv_pgf_vecPgf_pairOnes_zero [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j) (xj : ℕ)
    {zi : ℝ} (hzi : |zi| ≤ 1) :
    iteratedDeriv xj
        (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0 =
      iteratedDeriv xj (fun zj ↦ vecPgf (equalCompoundSum N Y) P (pairOnes i j zi zj)) 0 := by
  refine (eventuallyEq_nhds_zero_of_abs_le_one fun zj hzj ↦
    (vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun r ↦ ?_).symm).iteratedDeriv_eq xj
  by_cases hri : r = i
  · subst hri; simpa using hzi
  · by_cases hrj : r = j
    · subst hrj; rw [pairOnes_right hij]; exact hzj
    · simp [pairOnes_of_ne hri hrj]

private lemma iteratedDeriv_pgf_vecPgf_singleOnes_zero [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (j : ι) (xj : ℕ) :
    iteratedDeriv xj
        (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0 =
      (xj.factorial : ℝ) * P.real {ω | equalCompoundSum N Y ω j = xj} := by
  have hev := eventuallyEq_nhds_zero_of_abs_le_one
    (f := fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj)))
    (g := fun zj ↦ vecPgf (equalCompoundSum N Y) P (singleOnes j zj)) fun zj hzj ↦
    (vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun r ↦ by
      by_cases hrj : r = j
      · subst hrj; simpa using hzj
      · simp [singleOnes_of_ne hrj]).symm
  rw [hev.iteratedDeriv_eq xj,
    iteratedDeriv_vecPgf_singleOnes_zero
      (aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst) j xj]

/-- **Conditional PMF of coordinate `i` given coordinate `j` equals `xj`** (`i ≠ j`). -/
theorem cond_prob_equalCompoundSum_coord [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j) (xi xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    (P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]).real {ω | equalCompoundSum N Y ω i = xi} =
      (1 / (xi.factorial : ℝ)) *
        (iteratedDeriv xi (fun zi ↦ iteratedDeriv xj
            (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0) 0 /
          iteratedDeriv xj
            (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0) := by
  have hX : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst
  have hB_null : NullMeasurableSet {ω | equalCompoundSum N Y ω j = xj} P :=
    ((measurable_pi_apply j).comp_aemeasurable hX).nullMeasurable (measurableSet_singleton xj)
  have hev_zi := eventuallyEq_nhds_zero_of_abs_le_one fun zi hzi ↦
    iteratedDeriv_pgf_vecPgf_pairOnes_zero hN hY_indep hY_ident hNY hij xj hzi
  have hxi_ne : (xi.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xi.factorial_ne_zero
  have hxj_ne : (xj.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xj.factorial_ne_zero
  have hP_ne : P.real {ω | equalCompoundSum N Y ω j = xj} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc
  change (P[|{ω | equalCompoundSum N Y ω j = xj}]).real {ω | equalCompoundSum N Y ω i = xi} = _
  rw [cond_real_eq_div hB_null, hev_zi.iteratedDeriv_eq xi,
    iteratedDeriv_two_vecPgf_pairOnes_zero hX hij xi xj,
    iteratedDeriv_pgf_vecPgf_singleOnes_zero hN hY_indep hY_ident hNY j xj]
  change P.real {ω | equalCompoundSum N Y ω i = xi ∧ equalCompoundSum N Y ω j = xj} / _ = _
  field_simp [hxi_ne, hxj_ne, hP_ne]

/-- **Counterexample to differentiating the conditional-PMF denominator in coordinate `i` instead
of `j`**: for `Bin(2, 1/2)` count `N` and i.i.d. one-trial symmetric multinomial summands on
`Fin 2`, the true `z_1`-derivative denominator at `0` equals `3 / 8 > 0` and the conditional mass at
`(1, 1)` is nonzero, whereas differentiating `z ↦ pgf N P (vecPgf (Y 0) P (singleOnes 1 (z 1)))`
with respect to coordinate `0` at `0` yields `0`. -/
theorem conditionals_printed_denom_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → ℕ) (Y : ℕ → Ω → Fin 2 → ℕ),
      AEMeasurable N P ∧ iIndepFun Y P ∧ (∀ m, IdentDistrib (Y m) (Y 0) P P) ∧
      IndepFun N (fun ω m ↦ Y m ω) P ∧ P {ω | N ω = 0} ≠ 0 ∧ P {ω | N ω = 2} ≠ 0 ∧
      P {ω | equalCompoundSum N Y ω 1 = 1} ≠ 0 ∧
      0 < iteratedDeriv 1
        (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes 1 zj))) 0 ∧
      coordSliceDeriv 0 1
        (fun z : Fin 2 → ℝ ↦
          TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes 1 (z 1)))) 0 = 0 ∧
      (P[|(fun ω ↦ equalCompoundSum N Y ω 1) ← 1]).real
        {ω | equalCompoundSum N Y ω 0 = 1} ≠ 0 := by
  obtain ⟨hN, hY_indep, hY_ident, hNY, hN0_ne, hN2_ne, hpgf_N, hpgf_Y⟩ := binMultinomial_props 1
  let P := binMultinomialMeasure 1
  let Y : ℕ → BinMultinomialSpace → Fin 2 → ℕ := fun m ω ↦ ω.2 m
  have hdenom_eq : iteratedDeriv 1
      (fun zj ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (singleOnes 1 zj))) 0 =
      3 / 8 := by
    have hfun :
        (fun zj : ℝ ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (singleOnes 1 zj))) =
        fun zj ↦ (9 / 16 : ℝ) + (3 / 8) * zj + (1 / 16) * zj ^ 2 + 0 * zj ^ 3 + 0 * zj ^ 4 := by
      ext zj; rw [hpgf_N, hpgf_Y, singleOnes_of_ne (by decide : (0 : Fin 2) ≠ 1), singleOnes_self]
      ring
    rw [hfun, iteratedDeriv_one_quartic_zero]
  have hX1_ne : P {ω | equalCompoundSum Prod.fst Y ω 1 = 1} ≠ 0 := by
    have hmass := iteratedDeriv_pgf_vecPgf_singleOnes_zero hN hY_indep hY_ident hNY (1 : Fin 2) 1
    rw [hdenom_eq, Nat.factorial_one, Nat.cast_one, one_mul] at hmass
    exact (measureReal_ne_zero_iff (measure_ne_top P _)).mp (by linarith)
  refine ⟨BinMultinomialSpace, inferInstance, P, inferInstance, Prod.fst, Y, hN, hY_indep, hY_ident,
    hNY, hN0_ne, hN2_ne, hX1_ne, by linarith, ?_, ?_⟩
  · rw [coordSliceDeriv_def]
    have hconst : (fun t : ℝ ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (singleOnes 1
        (@Function.update (Fin 2) (fun _ ↦ ℝ) (Classical.typeDecidableEq (Fin 2)) 0 0 t 1)))) =
        fun _ : ℝ ↦ (9 / 16 : ℝ) := by
      ext t
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hupd : @Function.update (Fin 2) (fun _ ↦ ℝ)
          (Classical.typeDecidableEq (Fin 2)) 0 0 t 1 = 0 := by
        let _ : DecidableEq (Fin 2) := Classical.typeDecidableEq (Fin 2)
        exact Function.update_of_ne hne t (0 : Fin 2 → ℝ)
      rw [hupd, hpgf_N, hpgf_Y, singleOnes_of_ne (by decide : (0 : Fin 2) ≠ 1), singleOnes_self]
      ring
    rw [hconst, Pi.zero_apply, iteratedDeriv_one, deriv_const]
  · rw [cond_prob_equalCompoundSum_coord hN hY_indep hY_ident hNY (by decide : (0 : Fin 2) ≠ 1)
      1 1 hX1_ne, hdenom_eq]
    have hnum_inner : (fun zi : ℝ ↦ iteratedDeriv 1
        (fun zj ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (pairOnes 0 1 zi zj))) 0) =
        fun zi : ℝ ↦ (1 / 4 : ℝ) + (1 / 8) * zi + 0 * zi ^ 2 + 0 * zi ^ 3 + 0 * zi ^ 4 := by
      ext zi
      have hfun_zj : (fun zj : ℝ ↦ TauCeti.Probability.pgf Prod.fst P
          (vecPgf (Y 0) P (pairOnes 0 1 zi zj))) =
          fun zj : ℝ ↦ ((2 + zi) ^ 2 / 16) + ((2 + zi) / 8) * zj + (1 / 16) * zj ^ 2 +
            0 * zj ^ 3 + 0 * zj ^ 4 := by
        ext zj; rw [hpgf_N, hpgf_Y, pairOnes_left, pairOnes_right (by decide : (0 : Fin 2) ≠ 1)]
        ring
      rw [hfun_zj, iteratedDeriv_one_quartic_zero]; ring
    rw [hnum_inner, iteratedDeriv_one_quartic_zero]; norm_num

/-- **Conditional PGF of coordinate `i` given coordinate `j` equals `xj`** (`i ≠ j`, `|zi| ≤ 1`). -/
theorem cond_pgf_equalCompoundSum_coord [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j) (xj : ℕ)
    {zi : ℝ} (hzi : |zi| ≤ 1) (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0) :
    TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i)
        P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj] zi =
      iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0 /
        iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0 := by
  have hX : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst
  have hxj_ne : (xj.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr xj.factorial_ne_zero
  have hP_ne : P.real {ω | equalCompoundSum N Y ω j = xj} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc
  rw [iteratedDeriv_pgf_vecPgf_pairOnes_zero hN hY_indep hY_ident hNY hij xj hzi,
    iteratedDeriv_vecPgf_pairOnes_zero_eq_pgf_cond hX hij xj hzi hc,
    iteratedDeriv_pgf_vecPgf_singleOnes_zero hN hY_indep hY_ident hNY j xj]
  field_simp [hxj_ne, hP_ne]

/-- **Conditional expectation of coordinate `i` given coordinate `j` equals `xj`** via the left
derivative on `Set.Iic 1` at `1`. -/
theorem cond_integral_equalCompoundSum_coord_eq_derivWithin [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0)
    (hInt : Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
      P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) :
    (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) =
      derivWithin (fun zi ↦ iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0)
          (Set.Iic 1) 1 /
        iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0 := by
  let μ_c := P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]
  have : IsProbabilityMeasure μ_c := cond_isProbabilityMeasure hc
  have hXi_c : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) μ_c := by
    rw [show μ_c = cond P ((fun ω ↦ equalCompoundSum N Y ω j) ⁻¹' {xj}) from rfl,
      ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable
      (aemeasurable_equalCompoundSum hN fun m ↦
        (hY_ident m).aemeasurable_fst)).restrict.smul_measure _
  let Num : ℝ → ℝ := fun zi ↦ iteratedDeriv xj
    (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0
  let Den : ℝ := iteratedDeriv xj
    (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0
  have hDen_ne : Den ≠ 0 := by
    rw [show Den = _ from iteratedDeriv_pgf_vecPgf_singleOnes_zero hN hY_indep hY_ident hNY j xj]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr xj.factorial_ne_zero)
      ((measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc)
  have hEq_Icc : ∀ zi ∈ Set.Icc (-1 : ℝ) 1,
      Num zi = Den * TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i) μ_c zi :=
    fun zi hzi ↦ (((div_eq_iff hDen_ne).mp
      (cond_pgf_equalCompoundSum_coord hN hY_indep hY_ident hNY hij xj
        (abs_le.mpr hzi) hc).symm).trans (mul_comm _ _))
  have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝[Set.Iic 1] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioo (-1 : ℝ) 2, isOpen_Ioo, by norm_num, fun _ hz ↦ ⟨hz.1.1.le, hz.2⟩⟩
  have hev : Num =ᶠ[𝓝[Set.Iic 1] 1]
      fun zi ↦ Den * TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i) μ_c zi :=
    Filter.eventuallyEq_of_mem hmem hEq_Icc
  have hderiv : derivWithin Num (Set.Iic 1) 1 =
      Den * ∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂μ_c := by
    rw [hev.derivWithin_eq (hEq_Icc 1 (by norm_num))]
    exact ((hasDerivWithinAt_pgf_Iic_one hXi_c hInt).const_mul Den).derivWithin
      (uniqueDiffWithinAt_Iic 1)
  change (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂μ_c) = derivWithin Num (Set.Iic 1) 1 / Den
  rw [hderiv, mul_div_cancel_left₀ _ hDen_ne]

/-- Companion conditional-expectation formula under unconditional `P`-integrability. -/
theorem cond_integral_equalCompoundSum_coord_eq_derivWithin_of_integrable [Fintype ι]
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {i j : ι} (hij : i ≠ j) (xj : ℕ) (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0)
    (hInt : Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ)) P) :
    (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) =
      derivWithin (fun zi ↦ iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0)
          (Set.Iic 1) 1 /
        iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0 := by
  refine cond_integral_equalCompoundSum_coord_eq_derivWithin hN hY_indep hY_ident hNY hij xj hc ?_
  rw [ProbabilityTheory.cond]; exact hInt.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hc)

/-- Two-sided `deriv` corollary for the conditional expectation when differentiable at `1`. -/
theorem cond_integral_equalCompoundSum_coord_eq_deriv [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {i j : ι} (hij : i ≠ j) (xj : ℕ)
    (hc : P {ω | equalCompoundSum N Y ω j = xj} ≠ 0)
    (hInt : Integrable (fun ω ↦ (equalCompoundSum N Y ω i : ℝ))
      P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj])
    (hDiff : DifferentiableAt ℝ (fun zi ↦ iteratedDeriv xj
        (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0) 1) :
    (∫ ω, (equalCompoundSum N Y ω i : ℝ) ∂P[|(fun ω ↦ equalCompoundSum N Y ω j) ← xj]) =
      deriv (fun zi ↦ iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (pairOnes i j zi zj))) 0) 1 /
        iteratedDeriv xj
          (fun zj ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (singleOnes j zj))) 0 := by
  rw [cond_integral_equalCompoundSum_coord_eq_derivWithin hN hY_indep hY_ident hNY hij xj hc hInt,
    hDiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)]

end BivariateConditionals

/-! ### 5. Distribution of the Sum of All Coordinates -/

section CoordinateSum

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

/-- **PGF of the total coordinate sum** under explicit integrability. -/
theorem pgf_sum_equalCompoundSum_of_integrable [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) {z : ℝ}
    (hY_int : Integrable (fun ω ↦ |z| ^ ∑ r : ι, Y 0 ω r) P)
    (hN_int : Integrable (fun ω ↦ vecPgf (Y 0) P (fun _ ↦ |z|) ^ N ω) P) :
    TauCeti.Probability.pgf (fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r) P z =
      TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z)) := by
  rw [← vecPgf_const_eq_pgf_sum (equalCompoundSum N Y) P z]
  refine vecPgf_equalCompoundSum_of_integrable hN hY_indep hY_ident hNY ?_ hN_int
  exact hY_int.congr
    (Eventually.of_forall fun ω ↦ (Finset.prod_pow_eq_pow_sum Finset.univ _ _).symm)

/-- **PGF of the total coordinate sum on `[-1, 1]`**. -/
theorem pgf_sum_equalCompoundSum [Fintype ι] (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf (fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r) P z =
      TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z)) := by
  rw [← vecPgf_const_eq_pgf_sum (equalCompoundSum N Y) P z]
  exact vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun _ ↦ hz

private lemma iteratedDeriv_pgf_vecPgf_const_zero [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (s : ℕ) :
    iteratedDeriv s (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z))) 0 =
      (s.factorial : ℝ) * P.real {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} := by
  let S : Ω → ℕ := fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r
  have hS : AEMeasurable S P :=
    (Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∑ r : ι, v r)).comp_aemeasurable
      (aemeasurable_equalCompoundSum hN fun m ↦ (hY_ident m).aemeasurable_fst)
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS).mpr inferInstance
  have hev := eventuallyEq_nhds_zero_of_abs_le_one
    (f := fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z)))
    (g := TauCeti.Probability.pgf id (P.map S)) fun z hz ↦ by
      rw [TauCeti.Probability.pgf_map hS]
      exact (pgf_sum_equalCompoundSum hN hY_indep hY_ident hNY hz).symm
  rw [hev.iteratedDeriv_eq s, TauCeti.Probability.iteratedDeriv_pgf_zero,
    ← measureReal_eq_map_singleton hS s]

/-- **PMF of the total coordinate sum** via the `s`-th diagonal derivative at `0`. -/
theorem prob_sum_equalCompoundSum [Fintype ι] (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P) (hNY : IndepFun N (fun ω m ↦ Y m ω) P)
    (s : ℕ) :
    P.real {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} =
      iteratedDeriv s (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z))) 0 /
        (s.factorial : ℝ) := by
  rw [iteratedDeriv_pgf_vecPgf_const_zero hN hY_indep hY_ident hNY s,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr s.factorial_ne_zero)]

end CoordinateSum

/-! ### 6. Conditional Distribution and PGF Given the Total Sum, and Item 7 Counterexample -/

section GivenCoordinateSum

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℕ} {Y : ℕ → Ω → ι → ℕ}

private lemma iteratedDeriv_two_pgf_vecPgf_diagUpdate_zero [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) {m s : ℕ} (hms : m ≤ s) :
    iteratedDeriv (s - m) (fun z ↦ iteratedDeriv m
        (fun zi ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (diagUpdate i z zi))) 0) 0 =
      ((s - m).factorial : ℝ) * (m.factorial : ℝ) *
        P.real {ω | equalCompoundSum N Y ω i = m ∧ ∑ r : ι, equalCompoundSum N Y ω r = s} := by
  have hev_z := eventuallyEq_nhds_zero_of_abs_le_one
    (f := fun z ↦ iteratedDeriv m
      (fun zi ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (diagUpdate i z zi))) 0)
    (g := fun z ↦ iteratedDeriv m
      (fun zi ↦ vecPgf (equalCompoundSum N Y) P (diagUpdate i z zi)) 0) fun z hz ↦
    (eventuallyEq_nhds_zero_of_abs_le_one fun zi hzi ↦
      (vecPgf_equalCompoundSum hN hY_indep hY_ident hNY fun r ↦ by
        by_cases hri : r = i
        · subst hri; simpa using hzi
        · rw [diagUpdate_of_ne hri]; exact hz).symm).iteratedDeriv_eq m
  rw [hev_z.iteratedDeriv_eq (s - m),
    iteratedDeriv_two_vecPgf_diagUpdate_zero
      (aemeasurable_equalCompoundSum hN fun m' ↦ (hY_ident m').aemeasurable_fst) i hms]

/-- **Conditional PMF of coordinate `i` given the total coordinate sum equals `s`** (`m ≤ s`). -/
theorem cond_prob_equalCompoundSum_given_sum [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) {m s : ℕ} (hms : m ≤ s)
    (hc : P {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} ≠ 0) :
    (P[|(fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r) ← s]).real
        {ω | equalCompoundSum N Y ω i = m} =
      (s.choose m : ℝ) *
        (iteratedDeriv (s - m) (fun z ↦ iteratedDeriv m
            (fun zi ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (diagUpdate i z zi))) 0) 0 /
          iteratedDeriv s
            (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z))) 0) := by
  have hX : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m' ↦ (hY_ident m').aemeasurable_fst
  have hB_null : NullMeasurableSet {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} P :=
    ((Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∑ r : ι, v r)).comp_aemeasurable
      hX).nullMeasurable (measurableSet_singleton s)
  change (P[|{ω | (∑ r : ι, equalCompoundSum N Y ω r) = s}]).real
    {ω | equalCompoundSum N Y ω i = m} = _
  rw [cond_real_eq_div hB_null,
    iteratedDeriv_two_pgf_vecPgf_diagUpdate_zero hN hY_indep hY_ident hNY i hms,
    iteratedDeriv_pgf_vecPgf_const_zero hN hY_indep hY_ident hNY s]
  change P.real {ω | equalCompoundSum N Y ω i = m ∧ ∑ r : ι, equalCompoundSum N Y ω r = s} / _ = _
  have hchoose : (s.choose m : ℝ) * (m.factorial : ℝ) * ((s - m).factorial : ℝ) =
      (s.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hms
  have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hP_ne : P.real {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hc
  calc P.real {ω | equalCompoundSum N Y ω i = m ∧ ∑ r : ι, equalCompoundSum N Y ω r = s} /
        P.real {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s}
      = ((s.factorial : ℝ) *
          P.real {ω | equalCompoundSum N Y ω i = m ∧ ∑ r : ι, equalCompoundSum N Y ω r = s}) /
        ((s.factorial : ℝ) * P.real {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s}) := by
          field_simp [hs_ne, hP_ne]
    _ = (s.choose m : ℝ) *
        ((((s - m).factorial : ℝ) * (m.factorial : ℝ) *
          P.real {ω | equalCompoundSum N Y ω i = m ∧ ∑ r : ι, equalCompoundSum N Y ω r = s}) /
        ((s.factorial : ℝ) * P.real {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s})) := by
          rw [← hchoose]; ring

/-- **Conditional PGF of coordinate `i` given the total coordinate sum equals `s`**, valid for
every `zi : ℝ` with `(s.choose m : ℝ)` inside the sum over `m ∈ Finset.Iic s`. -/
theorem cond_pgf_equalCompoundSum_given_sum [Fintype ι] (hN : AEMeasurable N P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) (i : ι) (s : ℕ)
    (hc : P {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} ≠ 0) (zi : ℝ) :
    TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω i)
        P[|(fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r) ← s] zi =
      (∑ m ∈ Finset.Iic s,
          (s.choose m : ℝ) * zi ^ m *
            iteratedDeriv (s - m) (fun z ↦ iteratedDeriv m
              (fun zi' ↦ TauCeti.Probability.pgf N P
                (vecPgf (Y 0) P (diagUpdate i z zi'))) 0) 0) /
        iteratedDeriv s
          (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z))) 0 := by
  let μ_s := P[|(fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r) ← s]
  have : IsProbabilityMeasure μ_s := cond_isProbabilityMeasure hc
  have hX : AEMeasurable (equalCompoundSum N Y) P :=
    aemeasurable_equalCompoundSum hN fun m' ↦ (hY_ident m').aemeasurable_fst
  have hB_null : NullMeasurableSet {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} P :=
    ((Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∑ r : ι, v r)).comp_aemeasurable
      hX).nullMeasurable (measurableSet_singleton s)
  have hXi_s : AEMeasurable (fun ω ↦ equalCompoundSum N Y ω i) μ_s := by
    rw [show μ_s = cond P ((fun ω ↦ ∑ r : ι, equalCompoundSum N Y ω r) ⁻¹' {s})
      from rfl, ProbabilityTheory.cond]
    exact ((measurable_pi_apply i).comp_aemeasurable hX).restrict.smul_measure _
  let ν_i : Measure ℕ := μ_s.map (fun ω ↦ equalCompoundSum N Y ω i)
  have hν_zero : ∀ k : ℕ, k ∉ Finset.Iic s → ν_i {k} = 0 := fun k hk ↦ by
    have hgt : s < k := not_le.mp (by simpa only [Finset.mem_Iic] using hk)
    rw [Measure.map_apply_of_aemeasurable hXi_s (measurableSet_singleton k),
      show μ_s = cond P {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s} from rfl,
      ProbabilityTheory.cond, smul_apply, Measure.restrict_apply₀' hB_null]
    have hempty : ((fun ω ↦ equalCompoundSum N Y ω i) ⁻¹' {k} ∩
        {ω | (∑ r : ι, equalCompoundSum N Y ω r) = s}) = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have hle := Finset.single_le_sum (f := fun r ↦ equalCompoundSum N Y ω r)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hempty, measure_empty, smul_zero]
  have hν_sum_eq : ν_i = ∑ m ∈ Finset.Iic s, ν_i {m} • Measure.dirac m := by
    refine Measure.ext_of_singleton fun k ↦ ?_; rw [_root_.sum_apply]
    by_cases hk : k ∈ Finset.Iic s
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by
        simp [Measure.dirac_apply' m (measurableSet_singleton k), hmk.symm])
        (fun h ↦ absurd hk h)]; simp
    · rw [hν_zero k hk, Finset.sum_eq_zero fun m hm ↦ ?_]
      simp [Measure.dirac_apply' m (measurableSet_singleton k), show k ≠ m from fun h ↦ hk (h ▸ hm)]
  have hint_zi : Integrable (fun k : ℕ ↦ zi ^ k) ν_i := by
    rw [hν_sum_eq]
    exact integrable_finsetSum_measure.mpr fun m _ ↦
      (integrable_dirac (by simp)).smul_measure (measure_ne_top ν_i {m})
  rw [← TauCeti.Probability.pgf_map hXi_s zi,
    (TauCeti.Probability.hasSum_pgf_of_integrable ν_i hint_zi).tsum_eq.symm,
    tsum_eq_sum fun k hk ↦ by simp [measureReal_def, hν_zero k hk], Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← measureReal_eq_map_singleton hXi_s m,
    cond_prob_equalCompoundSum_given_sum hN hY_indep hY_ident hNY i (Finset.mem_Iic.mp hm) hc]
  ring

/-- **Counterexample to factoring `\binom{s}{m}` outside `\sum_{m=0}^s` in the conditional PGF
given the total coordinate sum**: for `Bin(2, 1/2)` count `N` and i.i.d. two-trial symmetric
multinomial summands on `Fin 2` at `s = 2`, `i = 0`, and `zi = 1`, the denominator equals `1 > 0`
and for **every** `m₀ : ℕ`, placing `(Nat.choose 2 m₀ : ℝ)` outside the sum differs from the
conditional PGF at `1`. -/
theorem cond_pgf_given_sum_printed_choose_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → ℕ) (Y : ℕ → Ω → Fin 2 → ℕ),
      AEMeasurable N P ∧ iIndepFun Y P ∧ (∀ m, IdentDistrib (Y m) (Y 0) P P) ∧
      IndepFun N (fun ω m ↦ Y m ω) P ∧ P {ω | N ω = 0} ≠ 0 ∧ P {ω | N ω = 2} ≠ 0 ∧
      P {ω | (∑ r : Fin 2, equalCompoundSum N Y ω r) = 2} ≠ 0 ∧
      0 < iteratedDeriv 2
        (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z))) 0 ∧
      ∀ m₀ : ℕ,
        (Nat.choose 2 m₀ : ℝ) *
          ((∑ m ∈ Finset.Iic 2, (1 : ℝ) ^ m *
              iteratedDeriv (2 - m) (fun z ↦ iteratedDeriv m
                (fun zi ↦ TauCeti.Probability.pgf N P
                  (vecPgf (Y 0) P (diagUpdate 0 z zi))) 0) 0) /
            iteratedDeriv 2
              (fun z ↦ TauCeti.Probability.pgf N P (vecPgf (Y 0) P (fun _ ↦ z))) 0) ≠
          TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum N Y ω 0)
            P[|(fun ω ↦ ∑ r : Fin 2, equalCompoundSum N Y ω r) ← 2] 1 := by
  obtain ⟨hN, hY_indep, hY_ident, hNY, hN0_ne, hN2_ne, hpgf_N, hpgf_Y⟩ := binMultinomial_props 2
  let P := binMultinomialMeasure 2
  let Y : ℕ → BinMultinomialSpace → Fin 2 → ℕ := fun m ω ↦ ω.2 m
  have hdenom_eq : iteratedDeriv 2
      (fun z ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (fun _ ↦ z))) 0 = 1 := by
    have hfun : (fun z : ℝ ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (fun _ ↦ z))) =
        fun z ↦ (1 / 4 : ℝ) + 0 * z + (1 / 2) * z ^ 2 + 0 * z ^ 3 + (1 / 4) * z ^ 4 := by
      ext z; rw [hpgf_N, hpgf_Y]; ring
    rw [hfun, iteratedDeriv_two_quartic_zero]; norm_num
  have hsum_ne : P {ω | (∑ r : Fin 2, equalCompoundSum Prod.fst Y ω r) = 2} ≠ 0 := by
    have hprob := prob_sum_equalCompoundSum hN hY_indep hY_ident hNY 2
    have hreal_ne : P.real {ω | (∑ r : Fin 2, equalCompoundSum Prod.fst Y ω r) = 2} ≠ 0 := by
      rw [hprob, hdenom_eq]; norm_num
    exact (measureReal_ne_zero_iff (measure_ne_top P _)).mp hreal_ne
  have hdiag_quartic : ∀ z : ℝ,
      (fun zi : ℝ ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (diagUpdate 0 z zi))) =
        fun zi ↦ ((16 + 8 * z ^ 2 + z ^ 4) / 64) + ((16 * z + 4 * z ^ 3) / 64) * zi +
          ((8 + 6 * z ^ 2) / 64) * zi ^ 2 + ((4 * z) / 64) * zi ^ 3 + (1 / 64) * zi ^ 4 :=
    fun z ↦ funext fun zi ↦ by
      rw [hpgf_N, hpgf_Y, diagUpdate_self, diagUpdate_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hD0 : iteratedDeriv 2 (fun z ↦ iteratedDeriv 0
      (fun zi ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (diagUpdate 0 z zi))) 0) 0 =
      1 / 4 := by
    have hfun : (fun z : ℝ ↦ iteratedDeriv 0
        (fun zi ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (diagUpdate 0 z zi))) 0) =
        fun z ↦ (1 / 4 : ℝ) + 0 * z + (1 / 8) * z ^ 2 + 0 * z ^ 3 + (1 / 64) * z ^ 4 := by
      ext z; rw [iteratedDeriv_zero, congr_fun (hdiag_quartic z) 0]; ring
    rw [hfun, iteratedDeriv_two_quartic_zero]; norm_num
  have hD1 : iteratedDeriv 1 (fun z ↦ iteratedDeriv 1
      (fun zi ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (diagUpdate 0 z zi))) 0) 0 =
      1 / 4 := by
    have hfun : (fun z : ℝ ↦ iteratedDeriv 1
        (fun zi ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (diagUpdate 0 z zi))) 0) =
        fun z ↦ (0 : ℝ) + (1 / 4) * z + 0 * z ^ 2 + (1 / 16) * z ^ 3 + 0 * z ^ 4 := by
      ext z; rw [hdiag_quartic, iteratedDeriv_one_quartic_zero]; ring
    rw [hfun, iteratedDeriv_one_quartic_zero]
  have hD2 : iteratedDeriv 0 (fun z ↦ iteratedDeriv 2
      (fun zi ↦ TauCeti.Probability.pgf Prod.fst P (vecPgf (Y 0) P (diagUpdate 0 z zi))) 0) 0 =
      1 / 4 := by
    rw [iteratedDeriv_zero, hdiag_quartic, iteratedDeriv_two_quartic_zero]; norm_num
  have htrue_one : TauCeti.Probability.pgf (fun ω ↦ equalCompoundSum Prod.fst Y ω 0)
      P[|(fun ω ↦ ∑ r : Fin 2, equalCompoundSum Prod.fst Y ω r) ← 2] 1 = 1 := by
    have : IsProbabilityMeasure (P[|(fun ω ↦ ∑ r : Fin 2, equalCompoundSum Prod.fst Y ω r) ← 2]) :=
      cond_isProbabilityMeasure hsum_ne
    rw [TauCeti.Probability.pgf_one, probReal_univ]
  refine ⟨BinMultinomialSpace, inferInstance, P, inferInstance, Prod.fst, Y, hN, hY_indep, hY_ident,
    hNY, hN0_ne, hN2_ne, hsum_ne, by linarith, fun m₀ ↦ ?_⟩
  have hIic : (Finset.Iic 2 : Finset ℕ) = {0, 1, 2} := by decide
  rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
    hD0, hD1, hD2, hdenom_eq, htrue_one]
  match m₀ with
  | 0 | 1 | 2 => norm_num
  | m₀ + 3 => rw [Nat.choose_eq_zero_of_lt (by omega : 2 < m₀ + 3)]; norm_num

end GivenCoordinateSum

end Papers.arxiv_1612_02978
