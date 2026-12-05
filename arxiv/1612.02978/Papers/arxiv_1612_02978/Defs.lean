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

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Independence.ConvolutionPower

import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Definitions and Generating-Function Infrastructure for Multivariate Compound Random Sums

This module develops the foundational definitions and analytical generating-function API for
multivariate discrete compound distributions with an equal number of summands
(`arXiv:1612.02978v1`):

1. **Dispersion, variation, and correlation indices**: Fisher index of dispersion `fisherIndex`,
   coefficient of variation `coeffVar`, joint coefficient of variation `jointCoeffVar`, and
   Pearson linear correlation coefficient `pearsonCorr`, together with almost-everywhere
   congruence, nonnegativity, symmetry, and squared-moment identities.
2. **Multivariate compound random sums**: sample-path stopped sums
   `equalCompoundSum` and mixture laws `compoundMeasure`
   representing the compound distribution class $C\,N\,Y$, together with coordinate projections,
   measurability, and law-identification bridges to additive convolution powers.
3. **Measure-based multivariate PGFs and coordinate embeddings**: `vecPgf`, univariate
   scalar-multiple PGF identities, and `DecidableEq`-free coordinate specialization maps
   (`singleOnes`, `pairOnes`, `diagUpdate`, `embedOnes`).
4. **Iterated coordinate slice derivatives and left-derivatives at $1$**: higher partial derivative
   operators (`coordSliceDeriv`, `foldSliceDeriv`,
   `multiSliceDeriv`), the factorial-moment integral representation of iterated
   coordinate slice derivatives of `vecPgf` inside the unit polydisc, joint and conditional mass /
   PGF extraction at $0$, and the left-derivative of `TauCeti.Probability.pgf` on $(-\infty, 1]$ at
   $1$.

## Main declarations

* `fisherIndex`, `coeffVar`, `jointCoeffVar`, `pearsonCorr`:
  Fisher dispersion index, univariate coefficient of variation, joint coefficient of variation,
  and Pearson linear correlation coefficient.
* `equalCompoundSum`, `compoundMeasure`: multivariate stopped
  random sum and its compound convolution-power mixture law.
* `hasLaw_equalCompoundSum`,
  `hasLaw_equalCompoundSum_of_hasLaw`: law of `equalCompoundSum N Y` for i.i.d.
  summands independent of the count $N$.
* `vecPgf`: measure-based multivariate probability generating function.
* `singleOnes`, `pairOnes`, `diagUpdate`,
  `embedOnes`: coordinate specialization vectors for univariate, bivariate,
  sum-given-coordinate, and arbitrary subset marginals.
* `coordSliceDeriv`, `foldSliceDeriv`,
  `multiSliceDeriv`: iterated coordinate partial derivative operators.
* `foldSliceDeriv_vecPgf_eq_integral`,
  `multiSliceDeriv_vecPgf_zero`: integral formula for mixed partial derivatives of
  `vecPgf` and joint point-mass recovery at $0$.
* `iteratedDeriv_vecPgf_pairOnes_zero`,
  `iteratedDeriv_vecPgf_pairOnes_zero_eq_pgf_cond`,
  `iteratedDeriv_vecPgf_singleOnes_zero`,
  `iteratedDeriv_two_vecPgf_pairOnes_zero`,
  `iteratedDeriv_two_vecPgf_diagUpdate_zero`: derivative extraction formulas at
  $0$ for univariate, bivariate, conditional, and sum-conditioned generating functions.
* `hasDerivWithinAt_pgf_Iic_one`, `derivWithin_pgf_Iic_one`:
  left-derivative of `TauCeti.Probability.pgf` on $(-\infty, 1]$ at $1$.

## Source correspondence

* `Pliska2016.tex`, Section 1 (line 74): `fisherIndex`,
  `coeffVar`, `jointCoeffVar`, `pearsonCorr`.
* `Pliska2016.tex`, Section 1, Eq. (1) (lines 76–83):
  `equalCompoundSum`, `compoundMeasure`,
  `hasLaw_equalCompoundSum`,
  `hasLaw_equalCompoundSum_of_hasLaw`.
* `Pliska2016.tex`, Section 2, Eqs. (3)–(21):
  `vecPgf`, `singleOnes`, `pairOnes`,
  `diagUpdate`, `embedOnes`,
  `coordSliceDeriv`, `foldSliceDeriv`,
  `multiSliceDeriv`, `foldSliceDeriv_vecPgf_eq_integral`,
  `multiSliceDeriv_vecPgf_zero`,
  `iteratedDeriv_vecPgf_pairOnes_zero`,
  `iteratedDeriv_vecPgf_pairOnes_zero_eq_pgf_cond`,
  `iteratedDeriv_two_vecPgf_pairOnes_zero`,
  `iteratedDeriv_two_vecPgf_diagUpdate_zero`,
  `hasDerivWithinAt_pgf_Iic_one`, `derivWithin_pgf_Iic_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_1612_02978

/-! ### 1. Dispersion and Variation Indices -/

section DispersionIndices

variable {Ω : Type*} [MeasurableSpace Ω] {X X' Y Y' : Ω → ℝ} {μ : Measure Ω}

private lemma covariance_congr_ae (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hωX hωY
  rw [hωX, hωY]

/-- The Fisher index of dispersion $\mathrm{FI}(X) = \mathrm{Var}(X) / \mathbb{E}[X]$ of a
real-valued random variable `X` with respect to `μ`. -/
def fisherIndex (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Var[X; μ] / ∫ ω, X ω ∂μ

/-- Definitional unfolding formula for `fisherIndex`. -/
theorem fisherIndex_def (X : Ω → ℝ) (μ : Measure Ω) :
    fisherIndex X μ = Var[X; μ] / ∫ ω, X ω ∂μ := (rfl)

/-- Almost-everywhere congruence for `fisherIndex`. -/
theorem fisherIndex_congr (hX : X =ᵐ[μ] X') :
    fisherIndex X μ = fisherIndex X' μ := by
  rw [fisherIndex_def, fisherIndex_def, variance_congr hX, integral_congr_ae hX]

@[simp, grind =]
theorem fisherIndex_zero (μ : Measure Ω) : fisherIndex (0 : Ω → ℝ) μ = 0 := by
  simp [fisherIndex_def]

@[simp, grind =]
theorem fisherIndex_zero_measure (X : Ω → ℝ) : fisherIndex X (0 : Measure Ω) = 0 := by
  simp [fisherIndex_def]

/-- When `0 ≤ ∫ ω, X ω ∂μ`, the Fisher index `fisherIndex X μ` is nonnegative. -/
theorem fisherIndex_nonneg (X : Ω → ℝ) (μ : Measure Ω) (hEX : 0 ≤ ∫ ω, X ω ∂μ) :
    0 ≤ fisherIndex X μ :=
  (fisherIndex_def X μ).symm ▸ div_nonneg (variance_nonneg X μ) hEX

/-- The coefficient of variation $\mathrm{CV}(X) = \sqrt{\mathrm{Var}(X)} / \mathbb{E}[X]$ of a
real-valued random variable `X` with respect to `μ`. -/
def coeffVar (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt Var[X; μ] / ∫ ω, X ω ∂μ

/-- Definitional unfolding formula for `coeffVar`. -/
theorem coeffVar_def (X : Ω → ℝ) (μ : Measure Ω) :
    coeffVar X μ = Real.sqrt Var[X; μ] / ∫ ω, X ω ∂μ := (rfl)

/-- Almost-everywhere congruence for `coeffVar`. -/
theorem coeffVar_congr (hX : X =ᵐ[μ] X') :
    coeffVar X μ = coeffVar X' μ := by
  rw [coeffVar_def, coeffVar_def, variance_congr hX, integral_congr_ae hX]

@[simp, grind =]
theorem coeffVar_zero (μ : Measure Ω) : coeffVar (0 : Ω → ℝ) μ = 0 := by
  simp [coeffVar_def]

@[simp, grind =]
theorem coeffVar_zero_measure (X : Ω → ℝ) : coeffVar X (0 : Measure Ω) = 0 := by
  simp [coeffVar_def]

/-- When `0 ≤ ∫ ω, X ω ∂μ`, the coefficient of variation `coeffVar X μ` is nonnegative. -/
theorem coeffVar_nonneg (X : Ω → ℝ) (μ : Measure Ω) (hEX : 0 ≤ ∫ ω, X ω ∂μ) :
    0 ≤ coeffVar X μ :=
  (coeffVar_def X μ).symm ▸ div_nonneg (Real.sqrt_nonneg _) hEX

/-- Squaring `coeffVar X μ` gives `Var[X; μ] / (∫ ω, X ω ∂μ) ^ 2`. -/
theorem coeffVar_sq (X : Ω → ℝ) (μ : Measure Ω) :
    coeffVar X μ ^ 2 = Var[X; μ] / (∫ ω, X ω ∂μ) ^ 2 := by
  rw [coeffVar_def, div_pow, Real.sq_sqrt (variance_nonneg X μ)]

/-- When `∫ ω, X ω ∂μ ≠ 0`, the Fisher index equals `(∫ ω, X ω ∂μ) * coeffVar X μ ^ 2`. -/
theorem fisherIndex_eq_mul_coeffVar_sq (X : Ω → ℝ) (μ : Measure Ω)
    (hEX : ∫ ω, X ω ∂μ ≠ 0) :
    fisherIndex X μ = (∫ ω, X ω ∂μ) * coeffVar X μ ^ 2 := by
  rw [fisherIndex_def, coeffVar_sq, sq]
  field_simp [hEX]

/-- The joint coefficient of variation
$\mathrm{CV}(X, Y) = \sqrt{\mathrm{cov}(X, Y) / (\mathbb{E}[X]\,\mathbb{E}[Y])}$ of two real-valued
random variables `X` and `Y` with respect to `μ`. -/
def jointCoeffVar (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt (cov[X, Y; μ] / ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ))

/-- Definitional unfolding formula for `jointCoeffVar`. -/
theorem jointCoeffVar_def (X Y : Ω → ℝ) (μ : Measure Ω) :
    jointCoeffVar X Y μ = Real.sqrt (cov[X, Y; μ] / ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ)) := (rfl)

/-- Almost-everywhere congruence for `jointCoeffVar`. -/
theorem jointCoeffVar_congr (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    jointCoeffVar X Y μ = jointCoeffVar X' Y' μ := by
  rw [jointCoeffVar_def, jointCoeffVar_def, covariance_congr_ae hX hY,
    integral_congr_ae hX, integral_congr_ae hY]

@[simp, grind =]
theorem jointCoeffVar_zero_left (Y : Ω → ℝ) (μ : Measure Ω) : jointCoeffVar 0 Y μ = 0 := by
  simp [jointCoeffVar_def]

@[simp, grind =]
theorem jointCoeffVar_zero_right (X : Ω → ℝ) (μ : Measure Ω) : jointCoeffVar X 0 μ = 0 := by
  simp [jointCoeffVar_def]

@[simp, grind =]
theorem jointCoeffVar_zero_measure (X Y : Ω → ℝ) : jointCoeffVar X Y (0 : Measure Ω) = 0 := by
  simp [jointCoeffVar_def]

/-- `jointCoeffVar X Y μ` is always nonnegative. -/
theorem jointCoeffVar_nonneg (X Y : Ω → ℝ) (μ : Measure Ω) : 0 ≤ jointCoeffVar X Y μ :=
  (jointCoeffVar_def X Y μ).symm ▸ Real.sqrt_nonneg _

/-- Symmetry of `jointCoeffVar` in its two random-variable arguments. -/
theorem jointCoeffVar_comm (X Y : Ω → ℝ) (μ : Measure Ω) :
    jointCoeffVar X Y μ = jointCoeffVar Y X μ := by
  rw [jointCoeffVar_def, jointCoeffVar_def, covariance_comm, mul_comm (∫ ω, X ω ∂μ)]

/-- When `0 ≤ cov[X, Y; μ]`, `0 < ∫ ω, X ω ∂μ`, and `0 < ∫ ω, Y ω ∂μ`, squaring
`jointCoeffVar X Y μ` recovers `cov[X, Y; μ] / ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ)`. -/
theorem jointCoeffVar_sq (hcov : 0 ≤ cov[X, Y; μ]) (hEX : 0 < ∫ ω, X ω ∂μ)
    (hEY : 0 < ∫ ω, Y ω ∂μ) :
    jointCoeffVar X Y μ ^ 2 = cov[X, Y; μ] / ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ) := by
  rw [jointCoeffVar_def, Real.sq_sqrt (div_nonneg hcov (mul_pos hEX hEY).le)]

/-- The Pearson linear correlation coefficient
$\mathrm{cor}(X, Y) = \mathrm{cov}(X, Y) / (\sqrt{\mathrm{Var}(X)}\,\sqrt{\mathrm{Var}(Y)})$
of two real-valued random variables `X` and `Y` with respect to `μ`. -/
def pearsonCorr (X Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  cov[X, Y; μ] / (Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ])

/-- Definitional unfolding formula for `pearsonCorr`. -/
theorem pearsonCorr_def (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ = cov[X, Y; μ] / (Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ]) := (rfl)

/-- Almost-everywhere congruence for `pearsonCorr`. -/
theorem pearsonCorr_congr (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    pearsonCorr X Y μ = pearsonCorr X' Y' μ := by
  rw [pearsonCorr_def, pearsonCorr_def, covariance_congr_ae hX hY,
    variance_congr hX, variance_congr hY]

@[simp, grind =]
theorem pearsonCorr_zero_left (Y : Ω → ℝ) (μ : Measure Ω) : pearsonCorr 0 Y μ = 0 := by
  simp [pearsonCorr_def]

@[simp, grind =]
theorem pearsonCorr_zero_right (X : Ω → ℝ) (μ : Measure Ω) : pearsonCorr X 0 μ = 0 := by
  simp [pearsonCorr_def]

@[simp, grind =]
theorem pearsonCorr_zero_measure (X Y : Ω → ℝ) : pearsonCorr X Y (0 : Measure Ω) = 0 := by
  simp [pearsonCorr_def]

/-- Symmetry of `pearsonCorr` in its two random-variable arguments. -/
theorem pearsonCorr_comm (X Y : Ω → ℝ) (μ : Measure Ω) :
    pearsonCorr X Y μ = pearsonCorr Y X μ := by
  rw [pearsonCorr_def, pearsonCorr_def, covariance_comm, mul_comm (Real.sqrt Var[X; μ])]

end DispersionIndices

/-! ### 2. Multivariate Compound Random Sums and Compound Mixture Laws -/

section EqualCompoundSum

/-- The stopped random sum $X_N(\omega) = \mathbf{1}_{\{N(\omega) > 0\}} \sum_{m=0}^{N(\omega)-1}
Y_m(\omega)$ of summands `Y` up to a common natural-valued count `N` in an additive commutative
monoid. -/
def equalCompoundSum {Ω α : Type*} [AddCommMonoid α] (N : Ω → ℕ) (Y : ℕ → Ω → α) (ω : Ω) : α :=
  if 0 < N ω then ∑ m ∈ Finset.range (N ω), Y m ω else 0

/-- Definitional unfolding formula for `equalCompoundSum`. -/
theorem equalCompoundSum_def {Ω α : Type*} [AddCommMonoid α] (N : Ω → ℕ) (Y : ℕ → Ω → α)
    (ω : Ω) :
    equalCompoundSum N Y ω = if 0 < N ω then ∑ m ∈ Finset.range (N ω), Y m ω else 0 := (rfl)

/-- Unconditional range-sum representation of `equalCompoundSum`, since the empty
range sum vanishes when `N ω = 0`. -/
@[simp, grind =]
theorem equalCompoundSum_eq_sum_range {Ω α : Type*} [AddCommMonoid α] (N : Ω → ℕ)
    (Y : ℕ → Ω → α) (ω : Ω) :
    equalCompoundSum N Y ω = ∑ m ∈ Finset.range (N ω), Y m ω := by
  rw [equalCompoundSum_def]
  split_ifs with h
  · rfl
  · simp [Nat.eq_zero_of_not_pos h]

/-- Vanishing of `equalCompoundSum N Y ω` when `N ω = 0`. -/
@[grind =]
theorem equalCompoundSum_zero_count {Ω α : Type*} [AddCommMonoid α] {N : Ω → ℕ}
    (Y : ℕ → Ω → α) {ω : Ω} (hN : N ω = 0) :
    equalCompoundSum N Y ω = 0 := by
  simp [hN]

/-- Vanishing of `equalCompoundSum 0 Y` at the zero count function. -/
@[simp, grind =]
theorem equalCompoundSum_zero_left {Ω α : Type*} [AddCommMonoid α] (Y : ℕ → Ω → α) :
    equalCompoundSum (0 : Ω → ℕ) Y = 0 := by
  ext ω
  simp

/-- Coordinatewise evaluation of a vector-valued `equalCompoundSum`. -/
theorem equalCompoundSum_apply {Ω ι β : Type*} [AddCommMonoid β] (N : Ω → ℕ)
    (Y : ℕ → Ω → ι → β) (ω : Ω) (i : ι) :
    equalCompoundSum N Y ω i = ∑ m ∈ Finset.range (N ω), Y m ω i := by
  rw [equalCompoundSum_eq_sum_range, Finset.sum_apply]

/-- Projecting a vector-valued `equalCompoundSum` onto coordinate `i` equals the univariate
`equalCompoundSum` of the `i`-th coordinate sequence. -/
theorem equalCompoundSum_coord_eq {Ω ι β : Type*} [AddCommMonoid β] (N : Ω → ℕ)
    (Y : ℕ → Ω → ι → β) (i : ι) :
    (fun ω ↦ equalCompoundSum N Y ω i) = equalCompoundSum N (fun m ω ↦ Y m ω i) := by
  ext ω
  rw [equalCompoundSum_apply, equalCompoundSum_eq_sum_range]

private lemma measurable_sum_range_prod {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] :
    Measurable (fun z : ℕ × (ℕ → α) ↦ ∑ m ∈ Finset.range z.1, z.2 m) :=
  measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun m _ ↦ measurable_pi_apply m

/-- Measurability of `equalCompoundSum N Y` when `N` and each summand `Y m` are measurable. -/
theorem measurable_equalCompoundSum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] {N : Ω → ℕ} {Y : ℕ → Ω → α}
    (hN : Measurable N) (hY : ∀ m, Measurable (Y m)) :
    Measurable (equalCompoundSum N Y) := by
  have heq : equalCompoundSum N Y =
      (fun z : ℕ × (ℕ → α) ↦ ∑ m ∈ Finset.range z.1, z.2 m) ∘
        (fun ω : Ω ↦ (N ω, fun m : ℕ ↦ Y m ω)) := by
    ext ω; simp [Function.comp_apply]
  exact heq ▸ measurable_sum_range_prod.comp (hN.prodMk (measurable_pi_iff.mpr hY))

/-- Almost-everywhere measurability of `equalCompoundSum N Y` when `N` and each summand `Y m` are
almost-everywhere measurable. -/
theorem aemeasurable_equalCompoundSum {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [AddCommMonoid α] [MeasurableAdd₂ α] {P : Measure Ω}
    {N : Ω → ℕ} {Y : ℕ → Ω → α} (hN : AEMeasurable N P) (hY : ∀ m, AEMeasurable (Y m) P) :
    AEMeasurable (equalCompoundSum N Y) P := by
  have heq : equalCompoundSum N Y =
      (fun z : ℕ × (ℕ → α) ↦ ∑ m ∈ Finset.range z.1, z.2 m) ∘
        (fun ω : Ω ↦ (N ω, fun m : ℕ ↦ Y m ω)) := by
    ext ω; simp [Function.comp_apply]
  exact heq ▸ measurable_sum_range_prod.comp_aemeasurable (hN.prodMk (aemeasurable_pi_iff.mpr hY))

/-- The compound distribution `ρ.bind ν.convolutionPower` on a measurable additive commutative
monoid, representing the compound law class $C\,N\,Y$ with count law `ρ` and summand law `ν`. -/
def compoundMeasure {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    (ρ : Measure ℕ) (ν : Measure α) : Measure α :=
  ρ.bind ν.convolutionPower

/-- Definitional unfolding formula for `compoundMeasure`. -/
theorem compoundMeasure_def {α : Type*} [MeasurableSpace α] [AddCommMonoid α]
    (ρ : Measure ℕ) (ν : Measure α) :
    compoundMeasure ρ ν = ρ.bind ν.convolutionPower := (rfl)

/-- When `ρ` and `ν` are probability measures, the compound law `compoundMeasure ρ ν` is a
probability measure. -/
scoped instance isProbabilityMeasure_compoundMeasure {α : Type*}
    [MeasurableSpace α] [AddCommMonoid α]
    (ρ : Measure ℕ) (ν : Measure α) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (compoundMeasure ρ ν) := by
  rw [compoundMeasure_def]
  exact isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (Eventually.of_forall fun _ ↦ inferInstance)

/-- If the summands `Y` form an independent sequence with common law `ν` and the count `N` has law
`ρ` independently of the sequence `Y`, then `equalCompoundSum N Y` has law
`compoundMeasure ρ ν`. -/
theorem hasLaw_equalCompoundSum_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] {P : Measure Ω} {N : Ω → ℕ} {Y : ℕ → Ω → α}
    {ρ : Measure ℕ} {ν : Measure α} (hY_indep : iIndepFun Y P)
    (hY_law : ∀ m, HasLaw (Y m) ν P) (hN_law : HasLaw N ρ P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) :
    HasLaw (equalCompoundSum N Y) (compoundMeasure ρ ν) P := by
  rw [compoundMeasure_def]
  exact (hY_indep.hasLaw_sum_range_bind hY_law hN_law hNY).congr
    (Eventually.of_forall fun ω ↦ equalCompoundSum_eq_sum_range N Y ω)

/-- If `Y` is an i.i.d. sequence of summands and `N` is an `AEMeasurable` count variable independent
of the sequence `Y`, then `equalCompoundSum N Y` has law
`compoundMeasure (P.map N) (P.map (Y 0))`. -/
theorem hasLaw_equalCompoundSum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [AddCommMonoid α] [MeasurableAdd₂ α] {P : Measure Ω} {N : Ω → ℕ} {Y : ℕ → Ω → α}
    (hN : AEMeasurable N P) (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (Y 0) P P)
    (hNY : IndepFun N (fun ω m ↦ Y m ω) P) :
    HasLaw (equalCompoundSum N Y) (compoundMeasure (P.map N) (P.map (Y 0))) P :=
  hasLaw_equalCompoundSum_of_hasLaw hY_indep
    (fun m ↦ ⟨(hY_ident m).aemeasurable_fst, (hY_ident m).map_eq⟩) ⟨hN, rfl⟩ hNY

end EqualCompoundSum

/-! ### 3. Measure-Based Multivariate PGF and Coordinate Embeddings -/

section VecPgf

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Measure-based multivariate probability generating function
$G_X(z) = \int_\Omega \prod_{i \in \iota} z_i^{X_i(\omega)}\,\mathrm{d}\mu(\omega)$ of a random
count vector `X : Ω → ι → ℕ` on a finite index type `ι`. -/
def vecPgf [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) (z : ι → ℝ) : ℝ :=
  ∫ ω, (∏ i : ι, z i ^ X ω i) ∂μ

/-- Definitional unfolding formula for `vecPgf`. -/
theorem vecPgf_def [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) (z : ι → ℝ) :
    vecPgf X μ z = ∫ ω, (∏ i : ι, z i ^ X ω i) ∂μ := (rfl)

/-- Almost-everywhere congruence for `vecPgf`. -/
theorem vecPgf_congr_ae [Fintype ι] {X Y : Ω → ι → ℕ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    vecPgf X μ = vecPgf Y μ := by
  funext z
  rw [vecPgf_def, vecPgf_def]
  exact integral_congr_ae (hXY.mono fun ω hω ↦ by simp [hω])

@[simp, grind =]
theorem vecPgf_zero_measure [Fintype ι] (X : Ω → ι → ℕ) (z : ι → ℝ) :
    vecPgf X (0 : Measure Ω) z = 0 := by
  simp [vecPgf_def]

@[simp, grind =]
theorem vecPgf_one [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) :
    vecPgf X μ 1 = μ.real Set.univ := by
  simp [vecPgf_def]

/-- Evaluating `vecPgf X μ` at `0` recovers the real measure `μ.real {ω | X ω = 0}` whenever `X` is
`AEMeasurable`. -/
theorem vecPgf_zero [Fintype ι] {X : Ω → ι → ℕ} {μ : Measure Ω} (hX : AEMeasurable X μ) :
    vecPgf X μ 0 = μ.real {ω | X ω = 0} := by
  have hprod : ∀ v : ι → ℕ, (∏ i : ι, (0 : ℝ) ^ v i) = Set.indicator {(0 : ι → ℕ)} 1 v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; simp
    · obtain ⟨i, hi⟩ : ∃ i : ι, v i ≠ 0 := by by_contra! h; exact hv (funext h)
      rw [Set.indicator_of_notMem (by simpa using hv),
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)]
  have hnull : NullMeasurableSet {ω | X ω = 0} μ :=
    hX.nullMeasurable (measurableSet_singleton (0 : ι → ℕ))
  have heq : (fun ω ↦ ∏ i : ι, (0 : ι → ℝ) i ^ X ω i) = Set.indicator {ω | X ω = 0} 1 := by
    ext ω; simpa [Pi.zero_apply, Set.indicator] using hprod (X ω)
  rw [vecPgf_def, heq, integral_indicator₀ hnull]
  simp

@[simp, grind =]
theorem vecPgf_id_zero [Fintype ι] (ν : Measure (ι → ℕ)) :
    vecPgf id ν 0 = ν.real {0} :=
  vecPgf_zero aemeasurable_id

/-- Pushforward law identity for `vecPgf`. -/
theorem vecPgf_map [Fintype ι] {X : Ω → ι → ℕ} {μ : Measure Ω} (hX : AEMeasurable X μ)
    (z : ι → ℝ) :
    vecPgf id (μ.map X) z = vecPgf X μ z := by
  rw [vecPgf_def, vecPgf_def, integral_map hX Measurable.of_discrete.aestronglyMeasurable]
  simp only [id_eq]

/-- Random vectors with law `ν` have multivariate PGF `vecPgf id ν`. -/
theorem HasLaw.vecPgf_eq [Fintype ι] {X : Ω → ι → ℕ} {ν : Measure (ι → ℕ)} {μ : Measure Ω}
    (hX : HasLaw X ν μ) (z : ι → ℝ) :
    vecPgf X μ z = vecPgf id ν z := by
  rw [← hX.map_eq, vecPgf_map hX.aemeasurable]

/-- On the unit hypercube `[-1, 1]^ι`, the monomial integrand `ω ↦ ∏ i, z i ^ X ω i` is integrable
under any finite measure whenever `X` is `AEMeasurable`. -/
theorem integrable_prod_pow_of_abs_le_one [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hX : AEMeasurable X μ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    Integrable (fun ω ↦ ∏ i : ι, z i ^ X ω i) μ := by
  have hm : AEMeasurable (fun ω ↦ ∏ i : ι, z i ^ X ω i) μ :=
    (Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∏ i : ι, z i ^ v i)).comp_aemeasurable hX
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
    (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (hz i))

/-- Under a probability measure, `|vecPgf X μ z| ≤ 1` whenever `∀ i, |z i| ≤ 1`. -/
theorem abs_vecPgf_le_one [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ι → ℕ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |vecPgf X μ z| ≤ 1 := by
  rw [vecPgf_def, ← Real.norm_eq_abs]
  have hbound : ∀ ω : Ω, ‖∏ i : ι, z i ^ X ω i‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (hz i))
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ))
    (Eventually.of_forall hbound)

/-- Multiplying a count random variable on the left by `s : ℕ` substitutes `z ^ s` into
`TauCeti.Probability.pgf`. -/
theorem pgf_mul_const_left (s : ℕ) (X : Ω → ℕ) (μ : Measure Ω) (z : ℝ) :
    TauCeti.Probability.pgf (fun ω ↦ s * X ω) μ z = TauCeti.Probability.pgf X μ (z ^ s) := by
  simp_rw [TauCeti.Probability.pgf_def, pow_mul]

/-- Multiplying a count random variable on the right by `s : ℕ` substitutes `z ^ s` into
`TauCeti.Probability.pgf`. -/
theorem pgf_mul_const_right (s : ℕ) (X : Ω → ℕ) (μ : Measure Ω) (z : ℝ) :
    TauCeti.Probability.pgf (fun ω ↦ X ω * s) μ z = TauCeti.Probability.pgf X μ (z ^ s) := by
  simp_rw [TauCeti.Probability.pgf_def, mul_comm _ s, pow_mul]

/-! #### Coordinate Embedding Vectors -/

/-- Vector in `ι → ℝ` taking value `zi` at coordinate `i` and `1` at every other coordinate. -/
def singleOnes (i : ι) (zi : ℝ) : ι → ℝ := by
  classical
  exact Function.update (fun _ : ι ↦ (1 : ℝ)) i zi

/-- Definitional characterization of `singleOnes`. -/
theorem singleOnes_def (i : ι) (zi : ℝ) (r : ι) :
    singleOnes i zi r = @ite ℝ (r = i) (Classical.propDecidable _) zi 1 := by
  change (let _ := Classical.typeDecidableEq ι;
    Function.update (fun _ : ι ↦ (1 : ℝ)) i zi r) = _
  simp only [Function.update_apply]
  congr

@[simp, grind =]
theorem singleOnes_self (i : ι) (zi : ℝ) : singleOnes i zi i = zi := by
  simp [singleOnes_def]

/-- At any coordinate `r ≠ i`, `singleOnes i zi r` evaluates to `1`. -/
theorem singleOnes_of_ne {i r : ι} (hri : r ≠ i) (zi : ℝ) : singleOnes i zi r = 1 := by
  simp [singleOnes_def, hri]

@[simp, grind =]
theorem singleOnes_one (i : ι) : singleOnes i 1 = 1 := by
  ext r
  by_cases hri : r = i
  · subst hri; simp
  · simp [singleOnes_of_ne hri]

/-- Evaluating `vecPgf X μ` at `singleOnes i z` recovers the univariate `TauCeti.Probability.pgf`
of the `i`-th coordinate at every `z : ℝ`. -/
theorem vecPgf_singleOnes_eq_pgf [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) (i : ι) (z : ℝ) :
    vecPgf X μ (singleOnes i z) = TauCeti.Probability.pgf (fun ω ↦ X ω i) μ z := by
  rw [vecPgf_def, TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.prod_eq_single i]
  · simp
  · intro r _ hri; simp [singleOnes_of_ne hri]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Vector in `ι → ℝ` placing `zi` at coordinate `i` and (when `i ≠ j`) `zj` at coordinate `j`, with
`1` elsewhere; if `i = j`, coordinate `i` takes value `zi` via updating `j` then `i`. -/
def pairOnes (i j : ι) (zi zj : ℝ) : ι → ℝ := by
  classical
  exact Function.update (Function.update (fun _ : ι ↦ (1 : ℝ)) j zj) i zi

/-- Definitional characterization of `pairOnes`. -/
theorem pairOnes_def (i j : ι) (zi zj : ℝ) (r : ι) :
    pairOnes i j zi zj r =
      @ite ℝ (r = i) (Classical.propDecidable _) zi
        (@ite ℝ (r = j) (Classical.propDecidable _) zj 1) := by
  change (let _ := Classical.typeDecidableEq ι;
    Function.update (Function.update (fun _ : ι ↦ (1 : ℝ)) j zj) i zi r) = _
  simp only [Function.update_apply]
  congr

@[simp, grind =]
theorem pairOnes_left (i j : ι) (zi zj : ℝ) : pairOnes i j zi zj i = zi := by
  simp [pairOnes_def]

/-- When `i ≠ j`, `pairOnes i j zi zj` evaluates to `zj` at coordinate `j`. -/
theorem pairOnes_right {i j : ι} (hij : i ≠ j) (zi zj : ℝ) : pairOnes i j zi zj j = zj := by
  simp [pairOnes_def, hij.symm]

/-- Outside `{i, j}`, `pairOnes i j zi zj` evaluates to `1`. -/
theorem pairOnes_of_ne {i j r : ι} (hri : r ≠ i) (hrj : r ≠ j) (zi zj : ℝ) :
    pairOnes i j zi zj r = 1 := by
  simp [pairOnes_def, hri, hrj]

/-- Setting `zi = 1` in `pairOnes i j zi zj` when `i ≠ j` reduces to `singleOnes j zj`. -/
theorem pairOnes_one_left {i j : ι} (hij : i ≠ j) (zj : ℝ) :
    pairOnes i j 1 zj = singleOnes j zj := by
  ext r
  by_cases hri : r = i
  · subst hri; rw [pairOnes_left, singleOnes_of_ne hij]
  · by_cases hrj : r = j
    · subst hrj; rw [pairOnes_right hij, singleOnes_self]
    · rw [pairOnes_of_ne hri hrj, singleOnes_of_ne hrj]

@[simp, grind =]
theorem pairOnes_one_right (i j : ι) (zi : ℝ) :
    pairOnes i j zi 1 = singleOnes i zi := by
  ext r
  by_cases hri : r = i
  · subst hri; simp
  · by_cases hrj : r = j
    · subst hrj; rw [pairOnes_right (Ne.symm hri), singleOnes_of_ne hri]
    · rw [pairOnes_of_ne hri hrj, singleOnes_of_ne hri]

/-- For `i ≠ j`, evaluating `vecPgf X μ` at `pairOnes i j zi zj` integrates
`zi ^ X ω i * zj ^ X ω j` against `μ`. -/
theorem vecPgf_pairOnes [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) {i j : ι} (hij : i ≠ j)
    (zi zj : ℝ) :
    vecPgf X μ (pairOnes i j zi zj) = ∫ ω, zi ^ X ω i * zj ^ X ω j ∂μ := by
  classical
  rw [vecPgf_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hmem_j : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem_j]
  have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, pairOnes i j zi zj r ^ X ω r = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      simp [pairOnes_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        (Finset.mem_erase.mp hr).1]
  rw [pairOnes_left, pairOnes_right hij, hrest, mul_one]

/-- Vector in `ι → ℝ` equal to `zi` at coordinate `i` and to `z` at every coordinate `r ≠ i`. -/
def diagUpdate (i : ι) (z zi : ℝ) : ι → ℝ := by
  classical
  exact Function.update (fun _ : ι ↦ z) i zi

/-- Definitional characterization of `diagUpdate`. -/
theorem diagUpdate_def (i : ι) (z zi : ℝ) (r : ι) :
    diagUpdate i z zi r = @ite ℝ (r = i) (Classical.propDecidable _) zi z := by
  change (let _ := Classical.typeDecidableEq ι; Function.update (fun _ : ι ↦ z) i zi r) = _
  simp only [Function.update_apply]
  congr

@[simp, grind =]
theorem diagUpdate_self (i : ι) (z zi : ℝ) : diagUpdate i z zi i = zi := by
  simp [diagUpdate_def]

/-- At any coordinate `r ≠ i`, `diagUpdate i z zi r` evaluates to `z`. -/
theorem diagUpdate_of_ne {i r : ι} (hri : r ≠ i) (z zi : ℝ) : diagUpdate i z zi r = z := by
  simp [diagUpdate_def, hri]

@[simp, grind =]
theorem diagUpdate_same (i : ι) (z : ℝ) : diagUpdate i z z = fun _ ↦ z := by
  ext r
  by_cases hri : r = i
  · subst hri; simp
  · simp [diagUpdate_of_ne hri]

/-- Evaluating `vecPgf X μ` on the constant diagonal `fun _ ↦ z` recovers the univariate PGF of the
total coordinate sum `ω ↦ ∑ i, X ω i`. -/
theorem vecPgf_const_eq_pgf_sum [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω) (z : ℝ) :
    vecPgf X μ (fun _ ↦ z) = TauCeti.Probability.pgf (fun ω ↦ ∑ i : ι, X ω i) μ z := by
  rw [vecPgf_def, TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.prod_pow_eq_pow_sum]

/-- Embedding vector in `ι → ℝ` placing `z m` at `e m` for `e : κ ↪ ι` and `1` outside
`Set.range e`. -/
def embedOnes (e : κ ↪ ι) (z : κ → ℝ) (j : ι) : ℝ := by
  classical
  exact if h : ∃ m : κ, e m = j then z (Classical.choose h) else 1

/-- Definitional characterization of `embedOnes`. -/
theorem embedOnes_def (e : κ ↪ ι) (z : κ → ℝ) (j : ι) :
    embedOnes e z j =
      @dite ℝ (∃ m : κ, e m = j) (Classical.propDecidable _)
        (fun h ↦ z (Classical.choose h)) (fun _ ↦ 1) := by
  change (let _ := Classical.propDecidable (∃ m : κ, e m = j);
    if h : ∃ m : κ, e m = j then z (Classical.choose h) else 1) = _
  congr

@[simp, grind =]
theorem embedOnes_apply_emb (e : κ ↪ ι) (z : κ → ℝ) (m : κ) :
    embedOnes e z (e m) = z m := by
  classical
  rw [embedOnes_def]
  have hex : ∃ m' : κ, e m' = e m := ⟨m, rfl⟩
  have hdec : @dite ℝ (∃ m' : κ, e m' = e m) (Classical.propDecidable _)
      (fun h ↦ z (Classical.choose h)) (fun _ ↦ 1) = z (Classical.choose hex) :=
    dite_eq_left hex
  rw [hdec]
  exact congrArg z (e.injective (Classical.choose_spec hex))

/-- Outside `Set.range e`, `embedOnes e z` evaluates to `1`. -/
theorem embedOnes_apply_of_notMem (e : κ ↪ ι) (z : κ → ℝ) {j : ι} (hj : j ∉ Set.range e) :
    embedOnes e z j = 1 := by
  classical
  rw [embedOnes_def]
  exact dite_eq_right (by simpa [Set.mem_range] using hj)

@[simp, grind =]
theorem embedOnes_one (e : κ ↪ ι) : embedOnes e 1 = 1 := by
  ext j
  by_cases hj : j ∈ Set.range e
  · rcases hj with ⟨m, rfl⟩; simp
  · simp [embedOnes_apply_of_notMem e 1 hj]

/-- Evaluating `vecPgf X μ` at `embedOnes e z` recovers `vecPgf (fun ω m ↦ X ω (e m)) μ z` for every
`z : κ → ℝ`. -/
theorem vecPgf_embedOnes [Fintype κ] [Fintype ι] (X : Ω → ι → ℕ) (μ : Measure Ω)
    (e : κ ↪ ι) (z : κ → ℝ) :
    vecPgf X μ (embedOnes e z) = vecPgf (fun ω m ↦ X ω (e m)) μ z := by
  classical
  rw [vecPgf_def, vecPgf_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [embedOnes_apply_emb]
  · intro j _ hj
    have hj_not : j ∉ Set.range e := fun ⟨m, hm⟩ ↦
      hj (Finset.mem_map.mpr ⟨m, Finset.mem_univ m, hm⟩)
    simp [embedOnes_apply_of_notMem e z hj_not]

end VecPgf

/-! ### 4. Iterated Coordinate Partial Derivatives and Left-Derivative at `1` -/

section SliceDerivatives

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Coordinate slice `m`-th derivative of `F : (ι → ℝ) → ℝ` with respect to coordinate `i` at `z`,
computed as `iteratedDeriv m (fun t ↦ F (Function.update z i t)) (z i)`. -/
def coordSliceDeriv (i : ι) (m : ℕ) (F : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ := by
  classical
  exact iteratedDeriv m (fun t ↦ F (Function.update z i t)) (z i)

/-- Definitional characterization of `coordSliceDeriv`. -/
theorem coordSliceDeriv_def (i : ι) (m : ℕ) (F : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    coordSliceDeriv i m F z =
      @iteratedDeriv ℝ _ ℝ _ _ m
        (fun t ↦ F (@Function.update ι (fun _ ↦ ℝ) (Classical.typeDecidableEq ι) z i t))
        (z i) := (rfl)

@[simp, grind =]
theorem coordSliceDeriv_zero (i : ι) (F : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    coordSliceDeriv i 0 F z = F z := by
  classical
  change iteratedDeriv 0 (fun t ↦ F (Function.update z i t)) (z i) = F z
  simp

/-- Folding coordinate slice derivatives along a list of coordinates `l` with orders `α i`. -/
def foldSliceDeriv (l : List ι) (α : ι → ℕ) (F : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  l.foldr (fun i G ↦ coordSliceDeriv i (α i) G) F

/-- Definitional unfolding formula for `foldSliceDeriv`. -/
theorem foldSliceDeriv_def (l : List ι) (α : ι → ℕ) (F : (ι → ℝ) → ℝ) :
    foldSliceDeriv l α F = l.foldr (fun i G ↦ coordSliceDeriv i (α i) G) F := (rfl)

@[simp, grind =]
theorem foldSliceDeriv_nil (α : ι → ℕ) (F : (ι → ℝ) → ℝ) :
    foldSliceDeriv [] α F = F := (rfl)

@[simp, grind =]
theorem foldSliceDeriv_cons (i : ι) (l : List ι) (α : ι → ℕ) (F : (ι → ℝ) → ℝ) :
    foldSliceDeriv (i :: l) α F = coordSliceDeriv i (α i) (foldSliceDeriv l α F) := (rfl)

/-- Mixed partial derivative operator $\frac{\partial^{\alpha_0 + \cdots + \alpha_{k-1}}}
{\partial z_0^{\alpha_0} \cdots \partial z_{k-1}^{\alpha_{k-1}}} F$ on `Fin k → ℝ`. -/
def multiSliceDeriv {k : ℕ} (α : Fin k → ℕ) (F : (Fin k → ℝ) → ℝ) : (Fin k → ℝ) → ℝ :=
  foldSliceDeriv (List.finRange k) α F

/-- Definitional unfolding formula for `multiSliceDeriv`. -/
theorem multiSliceDeriv_def {k : ℕ} (α : Fin k → ℕ) (F : (Fin k → ℝ) → ℝ) :
    multiSliceDeriv α F = foldSliceDeriv (List.finRange k) α F := (rfl)

/-- Local germ congruence for `coordSliceDeriv`: if `F` and `G` agree in a product-topology
neighborhood of `z`, then `coordSliceDeriv i m F z = coordSliceDeriv i m G z`. -/
theorem eventuallyEq_coordSliceDeriv {F G : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hFG : F =ᶠ[𝓝 z] G) (i : ι) (m : ℕ) :
    coordSliceDeriv i m F z = coordSliceDeriv i m G z := by
  classical
  have hcont : Continuous (fun t : ℝ ↦ Function.update z i t) :=
    continuous_const.update i continuous_id
  have hFG' : ∀ᶠ y in 𝓝 (Function.update z i (z i)), F y = G y := by
    rwa [Function.update_eq_self i z]
  have hslice : (fun t : ℝ ↦ F (Function.update z i t)) =ᶠ[𝓝 (z i)]
      (fun t : ℝ ↦ G (Function.update z i t)) :=
    hcont.continuousAt.eventually hFG'
  have h_upd_eq : (@Function.update ι (fun _ ↦ ℝ) (Classical.typeDecidableEq ι) z i) =
      Function.update z i := by ext t r; by_cases hri : r = i <;> simp [hri]
  rw [coordSliceDeriv_def, coordSliceDeriv_def, h_upd_eq]
  exact hslice.iteratedDeriv_eq m

private lemma eventuallyEq_coordSliceDeriv_nhds {F G : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hFG : F =ᶠ[𝓝 z] G) (i : ι) (m : ℕ) :
    coordSliceDeriv i m F =ᶠ[𝓝 z] coordSliceDeriv i m G := by
  obtain ⟨U, hU_eq, hU_open, hzU⟩ := eventually_nhds_iff.mp hFG
  exact eventually_nhds_iff.mpr
    ⟨U, fun y hy ↦ eventuallyEq_coordSliceDeriv
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) hU_eq) i m,
      hU_open, hzU⟩

/-- Local germ congruence for `foldSliceDeriv`: if `F =ᶠ[𝓝 z] G`, then
`foldSliceDeriv l α F z = foldSliceDeriv l α G z`. -/
theorem eventuallyEq_foldSliceDeriv {F G : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hFG : F =ᶠ[𝓝 z] G) (l : List ι) (α : ι → ℕ) :
    foldSliceDeriv l α F z = foldSliceDeriv l α G z := by
  have hnhds : ∀ l' : List ι,
      foldSliceDeriv l' α F =ᶠ[𝓝 z]
        foldSliceDeriv l' α G := fun l' ↦ by
    induction l' with
    | nil => simpa using hFG
    | cons i l'' ih =>
      simpa only [foldSliceDeriv_cons] using eventuallyEq_coordSliceDeriv_nhds ih i (α i)
  exact (hnhds l).eq_of_nhds

/-- Local germ congruence for `multiSliceDeriv`: if `F =ᶠ[𝓝 z] G`, then
`multiSliceDeriv α F z = multiSliceDeriv α G z`. -/
theorem eventuallyEq_multiSliceDeriv {k : ℕ} {F G : (Fin k → ℝ) → ℝ} {z : Fin k → ℝ}
    (hFG : F =ᶠ[𝓝 z] G) (α : Fin k → ℕ) :
    multiSliceDeriv α F z = multiSliceDeriv α G z :=
  eventuallyEq_foldSliceDeriv hFG (List.finRange k) α

/-! #### Power-Series Grouping Lemma for Slice Derivatives -/

private lemma hasSum_integral_nat_fibers {N : Ω → ℕ} (hN : AEMeasurable N μ)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    HasSum (fun n : ℕ ↦ ∫ ω in {ω | N ω = n}, f ω ∂μ) (∫ ω, f ω ∂μ) := by
  have hfib_null (n : ℕ) : NullMeasurableSet {ω | N ω = n} μ :=
    hN.nullMeasurable (measurableSet_singleton n)
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun n : ℕ ↦ {ω | N ω = n}) :=
    fun _ _ hmn ↦ Disjoint.aedisjoint (disjoint_left.mpr fun _ h1 h2 ↦ hmn (h1.symm.trans h2))
  have hiUnion : (⋃ n : ℕ, {ω | N ω = n}) = Set.univ := by ext; simp
  have hf_on : IntegrableOn f (⋃ n : ℕ, {ω | N ω = n}) μ := by
    rw [hiUnion]; exact hf.integrableOn
  have h := hasSum_integral_iUnion_ae hfib_null hdisj hf_on
  rwa [hiUnion, Measure.restrict_univ] at h

private lemma hasFPowerSeriesOnBall_integral_pow_mul [IsFiniteMeasure μ]
    {N : Ω → ℕ} (hN : AEMeasurable N μ) {W : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hW_meas : AEStronglyMeasurable W μ) (hW_bound : ∀ ω, ‖W ω‖ ≤ M) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ ∫ ω, W ω * t ^ N ω ∂μ)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ∫ ω in {ω | N ω = n}, W ω ∂μ) 0 1 := by
  let c : ℕ → ℝ := fun n ↦ ∫ ω in {ω | N ω = n}, W ω ∂μ
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hfib_null (n : ℕ) : NullMeasurableSet {ω | N ω = n} μ :=
    hN.nullMeasurable (measurableSet_singleton n)
  have hc_bound (n : ℕ) : ‖c n‖ ≤ M * μ.real {ω | N ω = n} := by
    simpa [c, mul_comm] using norm_integral_le_of_norm_le_const
      (μ := μ.restrict {ω | N ω = n}) (C := M) (Eventually.of_forall hW_bound)
  have hsum_meas : Summable (fun n : ℕ ↦ μ.real {ω | N ω = n}) := by
    have hmap : ∀ n : ℕ, μ.real {ω | N ω = n} = (μ.map N).real {n} := fun n ↦ by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hN (measurableSet_singleton n)]
      rfl
    simp_rw [hmap]
    have := μ.isFiniteMeasure_map N
    simpa using (TauCeti.Probability.hasSum_pgf (μ.map N) (t := 1) (by norm_num)).summable
  have hsum_c : Summable (fun n : ℕ ↦ ‖c n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hc_bound (hsum_meas.mul_left M)
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    simpa using p.le_radius_of_summable_norm (r := (1 : ℝ≥0))
      (hsum_c.congr fun n ↦ by simp [p])
  refine ⟨hp_rad, zero_lt_one, fun {t} ht ↦ ?_⟩
  have ht_lt : |t| < 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at ht
    simpa only [Real.norm_eq_abs] using ht
  have ht_int : Integrable (fun ω ↦ W ω * t ^ N ω) μ := by
    refine (integrable_const M).mono' (hW_meas.mul (hN.const_pow t).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    exact (mul_le_mul (hW_bound ω) (pow_le_one₀ (abs_nonneg t) ht_lt.le)
      (pow_nonneg (abs_nonneg t) _) hM).trans_eq (mul_one M)
  have hhasSum_fib := hasSum_integral_nat_fibers hN ht_int
  have hterm (n : ℕ) : (∫ ω in {ω | N ω = n}, W ω * t ^ N ω ∂μ) = c n * t ^ n := by
    have hae : ∀ᵐ ω ∂(μ.restrict {ω | N ω = n}), W ω * t ^ N ω = W ω * t ^ n := by
      filter_upwards [ae_restrict_mem₀ (hfib_null n)] with ω hω
      change N ω = n at hω
      rw [hω]
    rw [integral_congr_ae hae, integral_mul_const]
  simp_rw [hterm] at hhasSum_fib
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hhasSum_fib

private lemma exists_bound_descFactorial_mul_pow {z : ℝ} (hz : |z| < 1) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, ‖(n.descFactorial m : ℝ) * z ^ (n - m)‖ ≤ C := by
  have hpow_sum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ m) * |z| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by simpa using hz)
  have hsum_abs : Summable (fun n : ℕ ↦ (n.descFactorial m : ℝ) * |z| ^ (n - m)) := by
    have hshift : Summable (fun k : ℕ ↦ (((k + m).descFactorial m : ℝ)) * |z| ^ k) := by
      rcases eq_or_lt_of_le (abs_nonneg z) with hz0 | hzpos
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
        simp only [Finset.mem_singleton] at hk
        simp [← hz0, zero_pow hk]
      · have hmul_sum := (summable_nat_add_iff m
            (f := fun n : ℕ ↦ ((n : ℝ) ^ m) * |z| ^ n)).mpr hpow_sum
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (hmul_sum.mul_right (|z| ^ m)⁻¹)
        have hle : ((k + m).descFactorial m : ℝ) ≤ ((k + m : ℕ) : ℝ) ^ m := by
          exact_mod_cast (k + m).descFactorial_le_pow m
        have hcancel : ((k + m : ℕ) : ℝ) ^ m * |z| ^ (k + m) * (|z| ^ m)⁻¹ =
            ((k + m : ℕ) : ℝ) ^ m * |z| ^ k := by
          rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hzpos.ne'), mul_one]
        rw [hcancel]
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg hzpos.le k)
    refine ((add_left_injective m).summable_iff fun n hn ↦ ?_).mp
      (hshift.congr fun k ↦ by simp [Function.comp_apply, add_comm])
    have hlt : n < m := not_le.mp fun h ↦ hn ⟨n - m, Nat.sub_add_cancel h⟩
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  refine ⟨∑' n : ℕ, (n.descFactorial m : ℝ) * |z| ^ (n - m),
    tsum_nonneg fun _ ↦ by positivity, fun n ↦ ?_⟩
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs]
  exact hsum_abs.le_tsum n fun _ _ ↦ by positivity

private lemma exists_bound_prod_descFactorial_pow (S R : Finset ι) (α : ι → ℕ)
    {z : ι → ℝ} (hz_lt : ∀ i ∈ S, |z i| < 1) (hz_le : ∀ i ∈ R, |z i| ≤ 1) :
    ∃ M ≥ (0 : ℝ), ∀ v : ι → ℕ,
      ‖(∏ i ∈ S, ((v i).descFactorial (α i) : ℝ) * z i ^ (v i - α i)) *
        (∏ i ∈ R, z i ^ v i)‖ ≤ M := by
  choose C hC0 hCle using fun i : S ↦ exists_bound_descFactorial_mul_pow (hz_lt i.1 i.2) (α i.1)
  refine ⟨∏ i : S, C i, Finset.prod_nonneg fun i _ ↦ hC0 i, fun v ↦ ?_⟩
  rw [norm_mul]
  have h1 : ‖∏ i ∈ S, ((v i).descFactorial (α i) : ℝ) * z i ^ (v i - α i)‖ ≤ ∏ i : S, C i := by
    rw [norm_prod, ← Finset.prod_coe_sort S]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hCle i (v i.1)
  have h2 : ‖∏ i ∈ R, z i ^ v i‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hz_le i hi)
  exact (mul_le_mul h1 h2 (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ hC0 i)).trans_eq (mul_one _)

private lemma integrable_descFactorial_prod_vecPgf [Fintype ι] [DecidableEq ι] [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hX : AEMeasurable X μ) (S : Finset ι) (α : ι → ℕ) {z : ι → ℝ}
    (hz_lt : ∀ i ∈ S, |z i| < 1) (hz_le : ∀ i, i ∉ S → |z i| ≤ 1) :
    Integrable (fun ω ↦
      (∏ i ∈ S, ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i)) *
        (∏ i ∈ Finset.univ \ S, z i ^ X ω i)) μ := by
  obtain ⟨M, _, hM_le⟩ := exists_bound_prod_descFactorial_pow S (Finset.univ \ S) α hz_lt
    fun i hi ↦ hz_le i (Finset.mem_sdiff.mp hi).2
  have hm : AEMeasurable (fun ω ↦
      (∏ i ∈ S, ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i)) *
        (∏ i ∈ Finset.univ \ S, z i ^ X ω i)) μ :=
    (Measurable.of_discrete (f := fun v : ι → ℕ ↦
      (∏ i ∈ S, ((v i).descFactorial (α i) : ℝ) * z i ^ (v i - α i)) *
        (∏ i ∈ Finset.univ \ S, z i ^ v i))).comp_aemeasurable hX
  exact (integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ hM_le (X ω))

/-- **Master integral formula for folded coordinate slice derivatives of `vecPgf`**: for a finite
measure `μ`, an `AEMeasurable` count vector `X : Ω → ι → ℕ`, a duplicate-free coordinate list `l`,
and `z` satisfying `|z i| < 1` on `l` and `|z i| ≤ 1` outside `l`,
`foldSliceDeriv l α (vecPgf X μ) z` equals the integral of the falling-factorial monomial
product. -/
theorem foldSliceDeriv_vecPgf_eq_integral [Fintype ι] [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hX : AEMeasurable X μ) {l : List ι} (hl : l.Nodup)
    (α : ι → ℕ) {z : ι → ℝ} (hz_lt : ∀ i ∈ l, |z i| < 1)
    (hz_le : ∀ i, i ∉ l → |z i| ≤ 1) :
    foldSliceDeriv l α (vecPgf X μ) z =
      (let _ : DecidableEq ι := Classical.typeDecidableEq ι;
        ∫ ω, (∏ i ∈ l.toFinset,
            ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i)) *
          (∏ i ∈ Finset.univ \ l.toFinset, z i ^ X ω i) ∂μ) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  induction l generalizing z with
  | nil => simp [vecPgf_def]
  | cons j l' ih =>
    obtain ⟨hj_not_mem, hl'_nodup⟩ := List.nodup_cons.mp hl
    have hj_not_fin : j ∉ l'.toFinset := by simpa using hj_not_mem
    have hzj_lt : |z j| < 1 := hz_lt j List.mem_cons_self
    let R : Finset ι := (Finset.univ \ l'.toFinset).erase j
    let W : Ω → ℝ := fun ω ↦
      (∏ i ∈ l'.toFinset, ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i)) *
        (∏ i ∈ R, z i ^ X ω i)
    obtain ⟨M, hM0, hM_le⟩ := exists_bound_prod_descFactorial_pow l'.toFinset R α
      (fun i hi ↦ hz_lt i (List.mem_cons_of_mem j (List.mem_toFinset.mp hi)))
      fun i hi ↦ by
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hi_not : i ∉ l' := fun hmem ↦
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2 (List.mem_toFinset.mpr hmem)
        exact hz_le i (by simp [hij, hi_not])
    have hXj : AEMeasurable (fun ω ↦ X ω j) μ := (measurable_pi_apply j).comp_aemeasurable hX
    have hW_meas : AEStronglyMeasurable W μ :=
      ((Measurable.of_discrete (f := fun v : ι → ℕ ↦
        (∏ i ∈ l'.toFinset, ((v i).descFactorial (α i) : ℝ) * z i ^ (v i - α i)) *
          (∏ i ∈ R, z i ^ v i))).comp_aemeasurable hX).aestronglyMeasurable
    have hfps := hasFPowerSeriesOnBall_integral_pow_mul hXj hM0 hW_meas fun ω ↦ hM_le (X ω)
    have hslice_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        foldSliceDeriv l' α (vecPgf X μ) (Function.update z j t) =
          ∫ ω, W ω * t ^ X ω j ∂μ := fun t ht ↦ by
      have ht_abs : |t| < 1 := abs_lt.mpr ht
      have hupd_lt : ∀ i ∈ l', |Function.update z j t i| < 1 := fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hj_not_mem (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact hz_lt i (List.mem_cons_of_mem j hi)
      have hupd_le : ∀ i, i ∉ l' → |Function.update z j t i| ≤ 1 := fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; simpa using ht_abs.le
        · rw [Function.update_of_ne hij]; exact hz_le i (by simp [hij, hi])
      rw [ih hl'_nodup hupd_lt hupd_le]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hprod1 : (∏ i ∈ l'.toFinset, ((X ω i).descFactorial (α i) : ℝ) *
            Function.update z j t i ^ (X ω i - α i)) =
          ∏ i ∈ l'.toFinset, ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ hj_not_fin (h ▸ hi)
          rw [Function.update_of_ne hij]
      have hj_sdiff : j ∈ Finset.univ \ l'.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not_fin⟩
      have hprod2 : (∏ i ∈ Finset.univ \ l'.toFinset, Function.update z j t i ^ X ω i) =
          t ^ X ω j * ∏ i ∈ R, z i ^ X ω i := by
        rw [← Finset.mul_prod_erase (Finset.univ \ l'.toFinset) _ hj_sdiff, Function.update_self]
        exact congrArg (t ^ X ω j * ·) (Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])
      rw [hprod1, hprod2]
      dsimp only [W]
      ring
    have hev : (fun t ↦ foldSliceDeriv l' α (vecPgf X μ) (Function.update z j t)) =ᶠ[𝓝 (z j)]
        (fun t ↦ ∫ ω, W ω * t ^ X ω j ∂μ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (abs_lt.mp hzj_lt).1 (abs_lt.mp hzj_lt).2) hslice_eq
    have hzj_ball : ‖z j‖ₑ < (1 : ℝ≥0∞) := by
      rw [← ofReal_norm, ENNReal.ofReal_lt_one]
      simpa only [Real.norm_eq_abs] using hzj_lt
    rw [foldSliceDeriv_cons, coordSliceDeriv_def, hev.iteratedDeriv_eq (α j),
      hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow hzj_ball (α j)]
    have htarget_int := integrable_descFactorial_prod_vecPgf hX (j :: l').toFinset α
      (fun i hi ↦ hz_lt i (List.mem_toFinset.mp hi))
      (fun i hi ↦ hz_le i (fun hmem ↦ hi (List.mem_toFinset.mpr hmem)))
    have htarget_eq : ∀ ω : Ω,
        (∏ i ∈ (j :: l').toFinset, ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i)) *
          (∏ i ∈ Finset.univ \ (j :: l').toFinset, z i ^ X ω i) =
        ((X ω j).descFactorial (α j) : ℝ) * z j ^ (X ω j - α j) * W ω := fun ω ↦ by
      have hsdiff : Finset.univ \ insert j l'.toFinset = R := by ext i; simp [R]
      rw [List.toFinset_cons, Finset.prod_insert hj_not_fin, hsdiff]
      dsimp only [W]
      ring
    rw [← (hasSum_integral_nat_fibers hXj htarget_int).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hae : ∀ᵐ ω ∂(μ.restrict {ω | X ω j = n}),
        (∏ i ∈ (j :: l').toFinset, ((X ω i).descFactorial (α i) : ℝ) * z i ^ (X ω i - α i)) *
          (∏ i ∈ Finset.univ \ (j :: l').toFinset, z i ^ X ω i) =
        ((n.descFactorial (α j) : ℝ) * z j ^ (n - α j)) * W ω := by
      filter_upwards [ae_restrict_mem₀ (hXj.nullMeasurable (measurableSet_singleton n))] with ω hω
      change X ω j = n at hω
      rw [htarget_eq ω, hω]
    rw [integral_congr_ae hae, integral_const_mul]
    ring

/-! #### Joint, Marginal, and Conditional Derivative Extraction at `0` -/

private lemma descFactorial_mul_zero_pow_sub_eq_ite (k m : ℕ) :
    (k.descFactorial m : ℝ) * (0 : ℝ) ^ (k - m) = if k = m then (m.factorial : ℝ) else 0 := by
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · simp [hlt.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp [Nat.descFactorial_self]
  · simp [hgt.ne', zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- **Joint probability mass recovery via mixed partial derivatives at `0`**: for a finite measure
`μ` and an `AEMeasurable` random vector `X : Ω → Fin k → ℕ`, evaluating
`multiSliceDeriv x (vecPgf X μ)` at `0` yields `(∏ i, (x i)!) * μ.real {ω | X ω = x}`. -/
theorem multiSliceDeriv_vecPgf_zero {k : ℕ} [IsFiniteMeasure μ] {X : Ω → Fin k → ℕ}
    (hX : AEMeasurable X μ) (x : Fin k → ℕ) :
    multiSliceDeriv x (vecPgf X μ) 0 =
      (∏ i : Fin k, ((x i).factorial : ℝ)) * μ.real {ω | X ω = x} := by
  rw [multiSliceDeriv_def, foldSliceDeriv_vecPgf_eq_integral hX (List.nodup_finRange k) x
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)]
  let _ : DecidableEq (Fin k) := Classical.typeDecidableEq (Fin k)
  dsimp only
  have hfin : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) := by ext i; simp
  have heq : (fun ω ↦
      (∏ i ∈ (List.finRange k).toFinset,
          ((X ω i).descFactorial (x i) : ℝ) * (0 : (Fin k → ℝ)) i ^ (X ω i - x i)) *
        (∏ i ∈ Finset.univ \ (List.finRange k).toFinset,
          (0 : (Fin k → ℝ)) i ^ X ω i)) =
      Set.indicator {ω | X ω = x} (fun _ ↦ ∏ i : Fin k, ((x i).factorial : ℝ)) := by
    ext ω
    rw [hfin, Finset.sdiff_self, Finset.prod_empty, mul_one]
    simp_rw [Pi.zero_apply, descFactorial_mul_zero_pow_sub_eq_ite]
    by_cases hω : X ω = x
    · rw [Set.indicator_of_mem (by simpa using hω)]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [hω]
    · rw [Set.indicator_of_notMem (by simpa using hω)]
      obtain ⟨i, hi⟩ : ∃ i : Fin k, X ω i ≠ x i := by by_contra! h; exact hω (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hnull : NullMeasurableSet {ω | X ω = x} μ :=
    hX.nullMeasurable (measurableSet_singleton x)
  rw [heq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_comm]

/-- For `i ≠ j` and `|zi| ≤ 1`, the `xj`-th derivative at `0` of
`zj ↦ vecPgf X μ (pairOnes i j zi zj)` equals `(xj)! * ∫ ω in {ω | X ω j = xj}, zi ^ X ω i ∂μ`. -/
theorem iteratedDeriv_vecPgf_pairOnes_zero [Fintype ι] [IsFiniteMeasure μ] {X : Ω → ι → ℕ}
    (hX : AEMeasurable X μ) {i j : ι} (hij : i ≠ j) (xj : ℕ) {zi : ℝ} (hzi : |zi| ≤ 1) :
    iteratedDeriv xj (fun zj ↦ vecPgf X μ (pairOnes i j zi zj)) 0 =
      (xj.factorial : ℝ) * ∫ ω in {ω | X ω j = xj}, zi ^ X ω i ∂μ := by
  have hXj : AEMeasurable (fun ω ↦ X ω j) μ := (measurable_pi_apply j).comp_aemeasurable hX
  have hXi : AEMeasurable (fun ω ↦ X ω i) μ := (measurable_pi_apply i).comp_aemeasurable hX
  have hfps := hasFPowerSeriesOnBall_integral_pow_mul hXj zero_le_one
    (hXi.const_pow zi).aestronglyMeasurable fun ω ↦ by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg zi) hzi
  have hfun_eq : (fun zj : ℝ ↦ vecPgf X μ (pairOnes i j zi zj)) =
      fun zj : ℝ ↦ ∫ ω, zi ^ X ω i * zj ^ X ω j ∂μ := funext (vecPgf_pairOnes X μ hij zi)
  rw [hfun_eq, hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (by simp) xj, tsum_eq_single xj]
  · simp [Nat.descFactorial_self]
  · intro n hn
    have hzero : (n.descFactorial xj : ℝ) * (0 : ℝ) ^ (n - xj) = 0 := by
      rw [descFactorial_mul_zero_pow_sub_eq_ite, ite_eq_right hn]
    calc (n.descFactorial xj : ℝ) * (∫ ω in {ω | X ω j = n}, zi ^ X ω i ∂μ) * 0 ^ (n - xj)
        = ((n.descFactorial xj : ℝ) * 0 ^ (n - xj)) * ∫ ω in {ω | X ω j = n}, zi ^ X ω i ∂μ := by
          ring
      _ = 0 := by rw [hzero, zero_mul]

/-- When `μ {ω | X ω j = xj} ≠ 0` and `|zi| ≤ 1`, the `xj`-th derivative at `0` of
`zj ↦ vecPgf X μ (pairOnes i j zi zj)` equals `(xj)! * μ.real {ω | X ω j = xj}` times the
conditional PGF of `X · i` given `X · j = xj`. -/
theorem iteratedDeriv_vecPgf_pairOnes_zero_eq_pgf_cond [Fintype ι] [IsFiniteMeasure μ]
    {X : Ω → ι → ℕ} (hX : AEMeasurable X μ) {i j : ι} (hij : i ≠ j) (xj : ℕ) {zi : ℝ}
    (hzi : |zi| ≤ 1) (hc : μ {ω | X ω j = xj} ≠ 0) :
    iteratedDeriv xj (fun zj ↦ vecPgf X μ (pairOnes i j zi zj)) 0 =
      (xj.factorial : ℝ) * μ.real {ω | X ω j = xj} *
        TauCeti.Probability.pgf (fun ω ↦ X ω i) μ[|(fun ω ↦ X ω j) ← xj] zi := by
  rw [iteratedDeriv_vecPgf_pairOnes_zero hX hij xj hzi, TauCeti.Probability.pgf_def,
    ProbabilityTheory.cond]
  have hpre : (fun ω ↦ X ω j) ⁻¹' {xj} = {ω | X ω j = xj} := rfl
  rw [hpre, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def]
  have hpos : μ.real {ω | X ω j = xj} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top μ _)).mpr hc
  field_simp [hpos]

/-- The `xj`-th derivative at `0` of `zj ↦ vecPgf X μ (singleOnes j zj)` equals
`(xj)! * μ.real {ω | X ω j = xj}`. -/
theorem iteratedDeriv_vecPgf_singleOnes_zero [Fintype ι] [IsFiniteMeasure μ] {X : Ω → ι → ℕ}
    (hX : AEMeasurable X μ) (j : ι) (xj : ℕ) :
    iteratedDeriv xj (fun zj ↦ vecPgf X μ (singleOnes j zj)) 0 =
      (xj.factorial : ℝ) * μ.real {ω | X ω j = xj} := by
  have hXj : AEMeasurable (fun ω ↦ X ω j) μ := (measurable_pi_apply j).comp_aemeasurable hX
  have hfun : (fun zj ↦ vecPgf X μ (singleOnes j zj)) =
      TauCeti.Probability.pgf id (μ.map (fun ω ↦ X ω j)) := by
    ext zj; rw [vecPgf_singleOnes_eq_pgf, TauCeti.Probability.pgf_map hXj]
  have := μ.isFiniteMeasure_map (fun ω ↦ X ω j)
  rw [hfun, TauCeti.Probability.iteratedDeriv_pgf_zero]
  congr 1
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hXj (measurableSet_singleton xj)]
  rfl

/-- Iterating `zi`- and `zj`-derivatives at `(0, 0)` on `pairOnes i j zi zj` for `i ≠ j` recovers
`(xi)! * (xj)! * μ.real {ω | X ω i = xi ∧ X ω j = xj}`. -/
theorem iteratedDeriv_two_vecPgf_pairOnes_zero [Fintype ι] [IsFiniteMeasure μ] {X : Ω → ι → ℕ}
    (hX : AEMeasurable X μ) {i j : ι} (hij : i ≠ j) (xi xj : ℕ) :
    iteratedDeriv xi (fun zi ↦ iteratedDeriv xj (fun zj ↦ vecPgf X μ (pairOnes i j zi zj)) 0) 0 =
      (xi.factorial : ℝ) * (xj.factorial : ℝ) * μ.real {ω | X ω i = xi ∧ X ω j = xj} := by
  have hXj : AEMeasurable (fun ω ↦ X ω j) μ := (measurable_pi_apply j).comp_aemeasurable hX
  have hXi : AEMeasurable (fun ω ↦ X ω i) μ := (measurable_pi_apply i).comp_aemeasurable hX
  have hfib_null : NullMeasurableSet {ω | X ω j = xj} μ :=
    hXj.nullMeasurable (measurableSet_singleton xj)
  have hXi_res : AEMeasurable (fun ω ↦ X ω i) (μ.restrict {ω | X ω j = xj}) := hXi.restrict
  have hev : (fun zi : ℝ ↦ iteratedDeriv xj (fun zj ↦ vecPgf X μ (pairOnes i j zi zj)) 0) =ᶠ[𝓝 0]
      (fun zi : ℝ ↦ (xj.factorial : ℝ) *
        TauCeti.Probability.pgf id ((μ.restrict {ω | X ω j = xj}).map (fun ω ↦ X ω i)) zi) := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)) fun zi hzi ↦ ?_
    rw [iteratedDeriv_vecPgf_pairOnes_zero hX hij xj (abs_lt.mpr hzi).le,
      TauCeti.Probability.pgf_map hXi_res, TauCeti.Probability.pgf_def]
  have := (μ.restrict {ω | X ω j = xj}).isFiniteMeasure_map (fun ω ↦ X ω i)
  rw [hev.iteratedDeriv_eq xi, iteratedDeriv_const_mul_field,
    TauCeti.Probability.iteratedDeriv_pgf_zero]
  have hmeas_eq : ((μ.restrict {ω | X ω j = xj}).map (fun ω ↦ X ω i)).real {xi} =
      μ.real {ω | X ω i = xi ∧ X ω j = xj} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hXi_res (measurableSet_singleton xi),
      Measure.restrict_apply₀' hfib_null]
    congr 2
  rw [hmeas_eq]
  ring

/-- For `m ≤ s`, taking the `m`-th derivative in `zi` at `0` followed by the `(s - m)`-th derivative
in `z` at `0` of `vecPgf X μ (diagUpdate i z zi)` recovers
`((s - m))! * (m)! * μ.real {ω | X ω i = m ∧ ∑ r, X ω r = s}`. -/
theorem iteratedDeriv_two_vecPgf_diagUpdate_zero [Fintype ι] [IsFiniteMeasure μ] {X : Ω → ι → ℕ}
    (hX : AEMeasurable X μ) (i : ι) {m s : ℕ} (hms : m ≤ s) :
    iteratedDeriv (s - m)
        (fun z ↦ iteratedDeriv m (fun zi ↦ vecPgf X μ (diagUpdate i z zi)) 0) 0 =
      ((s - m).factorial : ℝ) * (m.factorial : ℝ) *
        μ.real {ω | X ω i = m ∧ ∑ r : ι, X ω r = s} := by
  classical
  let R : Ω → ℕ := fun ω ↦ ∑ r ∈ Finset.univ.erase i, X ω r
  have hXi : AEMeasurable (fun ω ↦ X ω i) μ := (measurable_pi_apply i).comp_aemeasurable hX
  have hR : AEMeasurable R μ :=
    (Measurable.of_discrete (f := fun v : ι → ℕ ↦ ∑ r ∈ Finset.univ.erase i, v r)).comp_aemeasurable
      hX
  have hdiag_eq : ∀ z zi : ℝ,
      vecPgf X μ (diagUpdate i z zi) = ∫ ω, z ^ R ω * zi ^ X ω i ∂μ := fun z zi ↦ by
    rw [vecPgf_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), diagUpdate_self]
    have hrest : ∏ r ∈ Finset.univ.erase i, diagUpdate i z zi r ^ X ω r = z ^ R ω := by
      have hcongr : ∏ r ∈ Finset.univ.erase i, diagUpdate i z zi r ^ X ω r =
          ∏ r ∈ Finset.univ.erase i, z ^ X ω r :=
        Finset.prod_congr rfl fun r hr ↦ by rw [diagUpdate_of_ne (Finset.mem_erase.mp hr).1]
      rw [hcongr, Finset.prod_pow_eq_pow_sum]
    rw [hrest, mul_comm]
  have hfib_null : NullMeasurableSet {ω | X ω i = m} μ :=
    hXi.nullMeasurable (measurableSet_singleton m)
  have hR_res : AEMeasurable R (μ.restrict {ω | X ω i = m}) := hR.restrict
  have hev : (fun z : ℝ ↦ iteratedDeriv m (fun zi ↦ vecPgf X μ (diagUpdate i z zi)) 0) =ᶠ[𝓝 0]
      (fun z : ℝ ↦ (m.factorial : ℝ) *
        TauCeti.Probability.pgf id ((μ.restrict {ω | X ω i = m}).map R) z) := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)) fun z hz ↦ ?_
    have hfps := hasFPowerSeriesOnBall_integral_pow_mul hXi zero_le_one
      (hR.const_pow z).aestronglyMeasurable fun ω ↦ by
        rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg z) (abs_lt.mpr hz).le
    rw [funext (hdiag_eq z), hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (by simp) m,
      tsum_eq_single m]
    · rw [TauCeti.Probability.pgf_map hR_res, TauCeti.Probability.pgf_def]
      simp [Nat.descFactorial_self]
    · intro n hn
      have hzero : (n.descFactorial m : ℝ) * (0 : ℝ) ^ (n - m) = 0 := by
        rw [descFactorial_mul_zero_pow_sub_eq_ite, ite_eq_right hn]
      calc (n.descFactorial m : ℝ) * (∫ ω in {ω | X ω i = n}, z ^ R ω ∂μ) * 0 ^ (n - m)
          = ((n.descFactorial m : ℝ) * 0 ^ (n - m)) * ∫ ω in {ω | X ω i = n}, z ^ R ω ∂μ := by
            ring
        _ = 0 := by rw [hzero, zero_mul]
  have := (μ.restrict {ω | X ω i = m}).isFiniteMeasure_map R
  rw [hev.iteratedDeriv_eq (s - m), iteratedDeriv_const_mul_field,
    TauCeti.Probability.iteratedDeriv_pgf_zero]
  have hmeas_eq : ((μ.restrict {ω | X ω i = m}).map R).real {s - m} =
      μ.real {ω | X ω i = m ∧ ∑ r : ι, X ω r = s} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hR_res (measurableSet_singleton (s - m)),
      Measure.restrict_apply₀' hfib_null]
    congr 2
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      dsimp only [R] at h1
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h2
      dsimp only [R]
      omega
  rw [hmeas_eq]
  ring

/-! #### Left-Derivative of Univariate PGF at `1` -/

/-- For a finite measure `μ` and an `AEMeasurable` count variable `Z : Ω → ℕ` with finite first
moment, `TauCeti.Probability.pgf Z μ` has left-derivative `∫ ω, (Z ω : ℝ) ∂μ` on `Set.Iic 1` at
`1`. -/
theorem hasDerivWithinAt_pgf_Iic_one [IsFiniteMeasure μ] {Z : Ω → ℕ}
    (hZ : AEMeasurable Z μ) (hInt : Integrable (fun ω ↦ (Z ω : ℝ)) μ) :
    HasDerivWithinAt (TauCeti.Probability.pgf Z μ) (∫ ω, (Z ω : ℝ) ∂μ) (Set.Iic 1) 1 := by
  let ν : Measure ℕ := μ.map Z
  have : IsFiniteMeasure ν := μ.isFiniteMeasure_map Z
  have hfun : TauCeti.Probability.pgf Z μ = TauCeti.Probability.pgf id ν :=
    funext fun z ↦ (TauCeti.Probability.pgf_map hZ z).symm
  have hInt_ν : Integrable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ)) ν := by
    simp only [Nat.descFactorial_one]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hZ).mpr hInt
  have hexp_eq : (∫ k : ℕ, (k.descFactorial 1 : ℝ) ∂ν) = ∫ ω, (Z ω : ℝ) ∂μ := by
    simp only [Nat.descFactorial_one]
    exact integral_map hZ Measurable.of_discrete.aestronglyMeasurable
  have hdiff : DifferentiableOn ℝ (TauCeti.Probability.pgf id ν) (Set.Ioo (-1) 1) :=
    (TauCeti.Probability.analyticOnNhd_pgf ν).differentiableOn
  have hcont_lim : ContinuousWithinAt (TauCeti.Probability.pgf id ν) (Set.Ioo (-1) 1) 1 := by
    rw [ContinuousWithinAt, TauCeti.Probability.pgf_one]
    have h1 : Tendsto (fun z : ℝ ↦ ∫ k : ℕ, z ^ k ∂ν) (𝓝[Set.Ioo (-1) 1] 1)
        (𝓝 (∫ _ : ℕ, (1 : ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℕ ↦ (1 : ℝ)) ?_ ?_
        (integrable_const (1 : ℝ)) ?_
      · filter_upwards with z; exact Measurable.of_discrete.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact Eventually.of_forall fun k ↦ by
          rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg z) (abs_lt.mpr hz).le
      · filter_upwards with k
        simpa using (tendsto_id'.2 nhdsWithin_le_nhds :
          Tendsto (fun z : ℝ ↦ z) (𝓝[Set.Ioo (-1) 1] 1) (𝓝 1)).pow k
    have hpgf_eq : TauCeti.Probability.pgf id ν = fun z : ℝ ↦ ∫ k : ℕ, z ^ k ∂ν :=
      funext fun z ↦ TauCeti.Probability.pgf_def id ν z
    have hconst_int : (∫ _ : ℕ, (1 : ℝ) ∂ν) = ν.real Set.univ := by simp
    rw [hpgf_eq, ← hconst_int]
    exact h1
  have hderiv_lim : Tendsto (fun z : ℝ ↦ deriv (TauCeti.Probability.pgf id ν) z) (𝓝[<] 1)
      (𝓝 (∫ ω, (Z ω : ℝ) ∂μ)) := by
    rw [← hexp_eq]
    simpa only [iteratedDeriv_one] using TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one
      hInt_ν
  rw [hfun]
  exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont_lim
    (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) hderiv_lim

/-- For a finite measure `μ` and an `AEMeasurable` count variable `Z : Ω → ℕ` with finite first
moment, `derivWithin (TauCeti.Probability.pgf Z μ) (Set.Iic 1) 1 = ∫ ω, (Z ω : ℝ) ∂μ`. -/
theorem derivWithin_pgf_Iic_one [IsFiniteMeasure μ] {Z : Ω → ℕ}
    (hZ : AEMeasurable Z μ) (hInt : Integrable (fun ω ↦ (Z ω : ℝ)) μ) :
    derivWithin (TauCeti.Probability.pgf Z μ) (Set.Iic 1) 1 = ∫ ω, (Z ω : ℝ) ∂μ :=
  (hasDerivWithinAt_pgf_Iic_one hZ hInt).derivWithin (uniqueDiffWithinAt_Iic 1)

end SliceDerivatives

end Papers.arxiv_1612_02978
