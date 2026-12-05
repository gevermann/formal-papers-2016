module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Calculus for Belief Propagation

This module formalizes the one-dimensional and multi-dimensional Gaussian density identities used
in Gaussian belief propagation for linearized AC power system state estimation:
1. Canonical real-parameterized Gaussian density `gaussianDensity` backed by
   `ProbabilityTheory.gaussianPDFReal`.
2. Pairwise Gaussian square-completion and density multiplication (`precisionCombine`,
   `meanCombine`).
3. Finite-product Gaussian aggregation (`aggVariance`, `aggMean`) for variable-to-factor messages
   and variable marginals.
4. Linear-Gaussian Lebesgue convolution over finite variable neighborhoods (`factorToVarMean`,
   `factorToVarVariance`).
5. A formal counterexample showing that omitting the minus sign in the Gaussian exponent yields a
   function bounded below by a positive constant and hence non-integrable on `ℝ`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. Canonical Gaussian PDF Bridge -/

private def nnrealOfPos {v : ℝ} (hv : 0 < v) : ℝ≥0 :=
  ⟨v, le_of_lt hv⟩

private lemma coe_nnrealOfPos {v : ℝ} (hv : 0 < v) : (nnrealOfPos hv : ℝ) = v := by
  unfold nnrealOfPos
  rfl

private lemma nnrealOfPos_ne_zero {v : ℝ} (hv : 0 < v) : nnrealOfPos hv ≠ 0 :=
  ne_of_apply_ne Subtype.val (ne_of_gt hv)

/-- One-dimensional Gaussian probability density function with mean `μ` and variance `v`, backed
by `ProbabilityTheory.gaussianPDFReal`. -/
def gaussianDensity (μ v x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal μ v.toNNReal x

/-- Definitional unfolding of `gaussianDensity`. -/
theorem gaussianDensity_def (μ v : ℝ) :
    gaussianDensity μ v = ProbabilityTheory.gaussianPDFReal μ v.toNNReal := by
  unfold gaussianDensity
  rfl

private lemma gaussianDensity_eq_nnrealOfPos {μ v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianDensity μ v x = ProbabilityTheory.gaussianPDFReal μ (nnrealOfPos hv) x := by
  have h : v.toNNReal = nnrealOfPos hv := by
    ext
    simp [Real.coe_toNNReal v (le_of_lt hv), coe_nnrealOfPos]
  rw [gaussianDensity_def, h]

/-- Closed-form exponential evaluation of `gaussianDensity` for strictly positive variance. -/
@[simp]
theorem gaussianDensity_eq_of_pos {μ v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianDensity μ v x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v)) := by
  rw [gaussianDensity_eq_nnrealOfPos hv, ProbabilityTheory.gaussianPDFReal_def]
  simp [coe_nnrealOfPos]

/-- Symmetry of the Gaussian density in its mean and evaluation point. -/
theorem gaussianDensity_symm (μ v x : ℝ) :
    gaussianDensity μ v x = gaussianDensity x v μ := by
  simp only [gaussianDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  congr 2
  ring

/-- Strict positivity of `gaussianDensity` for strictly positive variance. -/
theorem gaussianDensity_pos {μ v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 < gaussianDensity μ v x := by
  rw [gaussianDensity_eq_nnrealOfPos hv]
  exact ProbabilityTheory.gaussianPDFReal_pos μ _ x (nnrealOfPos_ne_zero hv)

/-- Nonnegativity of `gaussianDensity` for all real parameters. -/
theorem gaussianDensity_nonneg (μ v x : ℝ) :
    0 ≤ gaussianDensity μ v x := by
  rw [gaussianDensity_def]
  exact ProbabilityTheory.gaussianPDFReal_nonneg μ v.toNNReal x

/-- Upper bound on `gaussianDensity` by its peak normalization constant. -/
theorem gaussianDensity_le_inv_sqrt {μ v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianDensity μ v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [gaussianDensity_eq_of_pos hv]
  have hpref : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by positivity
  have hexp : Real.exp (-(x - μ) ^ 2 / (2 * v)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnum : -(x - μ) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp hpref

/-- Lebesgue integrability of `gaussianDensity μ v` on `ℝ`. -/
theorem integrable_gaussianDensity (μ v : ℝ) :
    Integrable (gaussianDensity μ v) := by
  rw [gaussianDensity_def]
  exact ProbabilityTheory.integrable_gaussianPDFReal μ v.toNNReal

/-- Unit total Lebesgue integral of `gaussianDensity μ v` for strictly positive variance. -/
theorem integral_gaussianDensity_eq_one {μ v : ℝ} (hv : 0 < v) :
    (∫ x : ℝ, gaussianDensity μ v x) = 1 := by
  simp only [gaussianDensity_eq_nnrealOfPos hv]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one μ (nnrealOfPos_ne_zero hv)

/-- Affine rescaling of the argument of a one-dimensional Gaussian density. -/
theorem gaussianDensity_add_mul {r v a c : ℝ} (hv : 0 < v) (hc : c ≠ 0) (x : ℝ) :
    gaussianDensity r v (a + c * x) =
      |c|⁻¹ * gaussianDensity (c⁻¹ * (r - a)) ((c ^ 2)⁻¹ * v) x := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hw : 0 < (c ^ 2)⁻¹ * v := mul_pos (inv_pos.mpr hc2) hv
  rw [gaussianDensity_eq_of_pos hv, gaussianDensity_eq_of_pos hw]
  have hsqrt :
      Real.sqrt (2 * Real.pi * ((c ^ 2)⁻¹ * v)) = |c|⁻¹ * Real.sqrt (2 * Real.pi * v) := by
    have h1 : 2 * Real.pi * ((c ^ 2)⁻¹ * v) = (c ^ 2)⁻¹ * (2 * Real.pi * v) := by ring
    rw [h1, Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hc2)), Real.sqrt_inv, Real.sqrt_sq_eq_abs]
  have hexp :
      -((a + c * x) - r) ^ 2 / (2 * v) =
        -(x - c⁻¹ * (r - a)) ^ 2 / (2 * ((c ^ 2)⁻¹ * v)) := by
    field_simp [hc, ne_of_gt hv]
    ring
  rw [hsqrt, hexp, mul_inv, inv_inv]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  calc
    (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - c⁻¹ * (r - a)) ^ 2 / (2 * ((c ^ 2)⁻¹ * v)))
      = |c|⁻¹ * |c| * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(x - c⁻¹ * (r - a)) ^ 2 / (2 * ((c ^ 2)⁻¹ * v)))) := by
        rw [inv_mul_cancel₀ habs, one_mul]
    _ = |c|⁻¹ * (|c| * (Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(x - c⁻¹ * (r - a)) ^ 2 / (2 * ((c ^ 2)⁻¹ * v)))) := by
        ring

/-! ### 2. Pairwise Gaussian Product and Completing the Square -/

/-- Combined variance of two independent Gaussian messages with variances `v₁` and `v₂`. -/
def precisionCombine (v₁ v₂ : ℝ) : ℝ :=
  (v₁⁻¹ + v₂⁻¹)⁻¹

/-- Definitional unfolding of `precisionCombine`. -/
theorem precisionCombine_def (v₁ v₂ : ℝ) :
    precisionCombine v₁ v₂ = (v₁⁻¹ + v₂⁻¹)⁻¹ := by
  unfold precisionCombine
  rfl

/-- Precision-weighted combined mean of two Gaussian messages `(r₁, v₁)` and `(r₂, v₂)`. -/
def meanCombine (r₁ v₁ r₂ v₂ : ℝ) : ℝ :=
  (r₁ / v₁ + r₂ / v₂) * precisionCombine v₁ v₂

/-- Definitional unfolding of `meanCombine`. -/
theorem meanCombine_def (r₁ v₁ r₂ v₂ : ℝ) :
    meanCombine r₁ v₁ r₂ v₂ = (r₁ / v₁ + r₂ / v₂) * precisionCombine v₁ v₂ := by
  unfold meanCombine
  rfl

/-- Positivity of `precisionCombine` when both input variances are strictly positive. -/
theorem precisionCombine_pos {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 < precisionCombine v₁ v₂ := by
  rw [precisionCombine_def]
  exact inv_pos.mpr (add_pos (inv_pos.mpr hv₁) (inv_pos.mpr hv₂))

/-- Rational form of `precisionCombine` for nonzero variances. -/
theorem precisionCombine_eq_mul_div_add {v₁ v₂ : ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    precisionCombine v₁ v₂ = v₁ * v₂ / (v₁ + v₂) := by
  rw [precisionCombine_def]
  field_simp [hv₁, hv₂]
  ring

/-- Rational form of `meanCombine` for nonzero variances. -/
theorem meanCombine_eq_div_add {r₁ v₁ r₂ v₂ : ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    meanCombine r₁ v₁ r₂ v₂ = (r₁ * v₂ + r₂ * v₁) / (v₁ + v₂) := by
  rw [meanCombine_def, precisionCombine_eq_mul_div_add hv₁ hv₂]
  field_simp [hv₁, hv₂]

/-- Algebraic completing-the-square identity for the sum of two weighted quadratic forms. -/
theorem gaussian_square_completion {x r₁ v₁ r₂ v₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hsum : v₁ + v₂ ≠ 0) :
    (x - r₁) ^ 2 / v₁ + (x - r₂) ^ 2 / v₂ =
      (x - meanCombine r₁ v₁ r₂ v₂) ^ 2 / precisionCombine v₁ v₂ +
        (r₁ - r₂) ^ 2 / (v₁ + v₂) := by
  rw [meanCombine_eq_div_add hv₁ hv₂, precisionCombine_eq_mul_div_add hv₁ hv₂]
  field_simp [hv₁, hv₂, hsum]
  ring

/-- Product of two one-dimensional Gaussian densities as a constant times a combined Gaussian
density. -/
theorem gaussianDensity_mul_gaussianDensity {r₁ v₁ r₂ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (x : ℝ) :
    gaussianDensity r₁ v₁ x * gaussianDensity r₂ v₂ x =
      gaussianDensity r₁ (v₁ + v₂) r₂ *
        gaussianDensity (meanCombine r₁ v₁ r₂ v₂) (precisionCombine v₁ v₂) x := by
  have hsum : 0 < v₁ + v₂ := add_pos hv₁ hv₂
  have hpc : 0 < precisionCombine v₁ v₂ := precisionCombine_pos hv₁ hv₂
  rw [gaussianDensity_eq_of_pos hv₁, gaussianDensity_eq_of_pos hv₂,
    gaussianDensity_eq_of_pos hsum, gaussianDensity_eq_of_pos hpc]
  have hsq :
      Real.sqrt (2 * Real.pi * v₁) * Real.sqrt (2 * Real.pi * v₂) =
        Real.sqrt (2 * Real.pi * (v₁ + v₂)) *
          Real.sqrt (2 * Real.pi * precisionCombine v₁ v₂) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [precisionCombine_eq_mul_div_add (ne_of_gt hv₁) (ne_of_gt hv₂)]
    field_simp [ne_of_gt hsum]
  have hpref :
      (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
        (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ *
          (Real.sqrt (2 * Real.pi * precisionCombine v₁ v₂))⁻¹ := by
    rw [← mul_inv, ← mul_inv, hsq]
  have hexp :
      Real.exp (-(x - r₁) ^ 2 / (2 * v₁)) * Real.exp (-(x - r₂) ^ 2 / (2 * v₂)) =
        Real.exp (-(r₂ - r₁) ^ 2 / (2 * (v₁ + v₂))) *
          Real.exp (-(x - meanCombine r₁ v₁ r₂ v₂) ^ 2 / (2 * precisionCombine v₁ v₂)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hcomp := gaussian_square_completion (x := x) (r₁ := r₁) (r₂ := r₂)
      (ne_of_gt hv₁) (ne_of_gt hv₂) (ne_of_gt hsum)
    have h1 : -(x - r₁) ^ 2 / (2 * v₁) + -(x - r₂) ^ 2 / (2 * v₂) =
        -((x - r₁) ^ 2 / v₁ + (x - r₂) ^ 2 / v₂) / 2 := by ring
    have h2 : -(r₂ - r₁) ^ 2 / (2 * (v₁ + v₂)) +
        -(x - meanCombine r₁ v₁ r₂ v₂) ^ 2 / (2 * precisionCombine v₁ v₂) =
        -((x - meanCombine r₁ v₁ r₂ v₂) ^ 2 / precisionCombine v₁ v₂ +
          (r₁ - r₂) ^ 2 / (v₁ + v₂)) / 2 := by
      have hsub : -(r₂ - r₁) ^ 2 / (2 * (v₁ + v₂)) = -(r₁ - r₂) ^ 2 / (v₁ + v₂) / 2 := by
        field_simp [ne_of_gt hsum]
        ring
      rw [hsub]
      ring
    rw [h1, h2, hcomp]
  calc
    (Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-(x - r₁) ^ 2 / (2 * v₁)) *
        ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(x - r₂) ^ 2 / (2 * v₂)))
      = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
          (Real.exp (-(x - r₁) ^ 2 / (2 * v₁)) * Real.exp (-(x - r₂) ^ 2 / (2 * v₂))) := by
        ring
    _ = ((Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ *
          (Real.sqrt (2 * Real.pi * precisionCombine v₁ v₂))⁻¹) *
          (Real.exp (-(r₂ - r₁) ^ 2 / (2 * (v₁ + v₂))) *
            Real.exp (-(x - meanCombine r₁ v₁ r₂ v₂) ^ 2 /
              (2 * precisionCombine v₁ v₂))) := by
        rw [hpref, hexp]
    _ = (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ * Real.exp (-(r₂ - r₁) ^ 2 / (2 * (v₁ + v₂))) *
          ((Real.sqrt (2 * Real.pi * precisionCombine v₁ v₂))⁻¹ *
            Real.exp (-(x - meanCombine r₁ v₁ r₂ v₂) ^ 2 /
              (2 * precisionCombine v₁ v₂))) := by
        ring

/-! ### 3. Finite Product of 1D Gaussians -/

/-- Combined variance of a nonempty finite family of independent Gaussian messages. -/
def aggVariance {ι : Type*} (S : Finset ι) (v : ι → ℝ) : ℝ :=
  (∑ a ∈ S, (v a)⁻¹)⁻¹

/-- Definitional unfolding of `aggVariance`. -/
theorem aggVariance_def {ι : Type*} (S : Finset ι) (v : ι → ℝ) :
    aggVariance S v = (∑ a ∈ S, (v a)⁻¹)⁻¹ := by
  unfold aggVariance
  rfl

/-- Precision-weighted combined mean of a nonempty finite family of Gaussian messages. -/
def aggMean {ι : Type*} (S : Finset ι) (r v : ι → ℝ) : ℝ :=
  (∑ a ∈ S, r a / v a) * aggVariance S v

/-- Definitional unfolding of `aggMean`. -/
theorem aggMean_def {ι : Type*} (S : Finset ι) (r v : ι → ℝ) :
    aggMean S r v = (∑ a ∈ S, r a / v a) * aggVariance S v := by
  unfold aggMean
  rfl

/-- Positivity of `aggVariance` for a nonempty finite set with strictly positive variances. -/
theorem aggVariance_pos {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {v : ι → ℝ}
    (hv : ∀ a ∈ S, 0 < v a) :
    0 < aggVariance S v := by
  rw [aggVariance_def]
  exact inv_pos.mpr (Finset.sum_pos (fun a ha ↦ inv_pos.mpr (hv a ha)) hS)

private theorem aggVariance_singleton {ι : Type*} (a : ι) (v : ι → ℝ) :
    aggVariance {a} v = v a := by
  simp [aggVariance_def]

private theorem aggMean_singleton {ι : Type*} (a : ι) (r v : ι → ℝ) (hv : v a ≠ 0) :
    aggMean {a} r v = r a := by
  simp [aggMean_def, aggVariance_singleton, div_mul_cancel₀ _ hv]

private theorem aggVariance_insert {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι}
    (ha : a ∉ S) (v : ι → ℝ) :
    aggVariance (insert a S) v = precisionCombine (v a) (aggVariance S v) := by
  simp [aggVariance_def, precisionCombine_def, Finset.sum_insert ha]

private theorem aggMean_insert {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι}
    (ha : a ∉ S) (hS : S.Nonempty) {r v : ι → ℝ} (hv : ∀ b ∈ S, 0 < v b) :
    aggMean (insert a S) r v =
      meanCombine (r a) (v a) (aggMean S r v) (aggVariance S v) := by
  have hvS : 0 < aggVariance S v := aggVariance_pos hS hv
  have hsum : (∑ b ∈ S, r b / v b) = aggMean S r v / aggVariance S v := by
    rw [aggMean_def, mul_div_cancel_right₀ _ (ne_of_gt hvS)]
  rw [aggMean_def, Finset.sum_insert ha, hsum, aggVariance_insert ha, meanCombine_def]

/-- A finite nonempty product of one-dimensional Gaussian densities equals a positive constant
multiple of a single Gaussian density with variance `aggVariance` and mean `aggMean`. -/
theorem prod_gaussianDensity_eq_const_mul {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {r v : ι → ℝ} (hv : ∀ a ∈ S, 0 < v a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      (∏ a ∈ S, gaussianDensity (r a) (v a) x) =
        C * gaussianDensity (aggMean S r v) (aggVariance S v) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact absurd hS Finset.not_nonempty_empty
  | @insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hva : 0 < v a := hv a (Finset.mem_singleton_self a)
      simp [aggVariance_singleton, aggMean_singleton a r v (ne_of_gt hva)]
    · have hvS : ∀ b ∈ S, 0 < v b := fun b hb ↦ hv b (Finset.mem_insert_of_mem hb)
      have hva : 0 < v a := hv a (Finset.mem_insert_self a S)
      obtain ⟨C₀, hC₀, hprod₀⟩ := ih hSne hvS
      have hvagg : 0 < aggVariance S v := aggVariance_pos hSne hvS
      refine ⟨C₀ * gaussianDensity (r a) (v a + aggVariance S v) (aggMean S r v),
        mul_pos hC₀ (gaussianDensity_pos (add_pos hva hvagg) _), fun x ↦ ?_⟩
      rw [Finset.prod_insert ha, hprod₀ x, aggMean_insert ha hSne hvS, aggVariance_insert ha]
      calc
        gaussianDensity (r a) (v a) x *
            (C₀ * gaussianDensity (aggMean S r v) (aggVariance S v) x)
          = C₀ * (gaussianDensity (r a) (v a) x *
              gaussianDensity (aggMean S r v) (aggVariance S v) x) := by ring
        _ = C₀ * (gaussianDensity (r a) (v a + aggVariance S v) (aggMean S r v) *
              gaussianDensity (meanCombine (r a) (v a) (aggMean S r v) (aggVariance S v))
                (precisionCombine (v a) (aggVariance S v)) x) := by
          rw [gaussianDensity_mul_gaussianDensity hva hvagg x]
        _ = C₀ * gaussianDensity (r a) (v a + aggVariance S v) (aggMean S r v) *
              gaussianDensity (meanCombine (r a) (v a) (aggMean S r v) (aggVariance S v))
                (precisionCombine (v a) (aggVariance S v)) x := by ring

/-! ### 4. Linear-Gaussian Convolution and Factor-to-Variable Marginalization -/

/-- One-variable linear-Gaussian marginalization integral over `ℝ`. -/
theorem integral_gaussianDensity_linear_mul {r a c m v₀ v₁ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    (∫ y : ℝ, gaussianDensity r v₀ (a + c * y) * gaussianDensity m v₁ y) =
      gaussianDensity r (v₀ + c ^ 2 * v₁) (a + c * m) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [MeasureTheory.integral_const_mul, integral_gaussianDensity_eq_one hv₁, mul_one]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hw : 0 < (c ^ 2)⁻¹ * v₀ := mul_pos (inv_pos.mpr hc2) hv₀
    have hpc : 0 < precisionCombine ((c ^ 2)⁻¹ * v₀) v₁ := precisionCombine_pos hw hv₁
    have hpt : ∀ y : ℝ,
        gaussianDensity r v₀ (a + c * y) * gaussianDensity m v₁ y =
          (|c|⁻¹ * gaussianDensity (c⁻¹ * (r - a)) ((c ^ 2)⁻¹ * v₀ + v₁) m) *
            gaussianDensity (meanCombine (c⁻¹ * (r - a)) ((c ^ 2)⁻¹ * v₀) m v₁)
              (precisionCombine ((c ^ 2)⁻¹ * v₀) v₁) y := by
      intro y
      rw [gaussianDensity_add_mul hv₀ hc y, mul_assoc,
        gaussianDensity_mul_gaussianDensity hw hv₁ y]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, integral_gaussianDensity_eq_one hpc, mul_one]
    have hvsum : 0 < v₀ + c ^ 2 * v₁ := add_pos hv₀ (mul_pos hc2 hv₁)
    rw [gaussianDensity_eq_of_pos (add_pos hw hv₁), gaussianDensity_eq_of_pos hvsum]
    have hsqrt :
        Real.sqrt (2 * Real.pi * ((c ^ 2)⁻¹ * v₀ + v₁)) =
          |c|⁻¹ * Real.sqrt (2 * Real.pi * (v₀ + c ^ 2 * v₁)) := by
      have h1 :
          2 * Real.pi * ((c ^ 2)⁻¹ * v₀ + v₁) =
            (c ^ 2)⁻¹ * (2 * Real.pi * (v₀ + c ^ 2 * v₁)) := by
        field_simp [hc]
      rw [h1, Real.sqrt_mul (inv_nonneg.mpr (le_of_lt hc2)), Real.sqrt_inv, Real.sqrt_sq_eq_abs]
    have hexp :
        -(m - c⁻¹ * (r - a)) ^ 2 / (2 * ((c ^ 2)⁻¹ * v₀ + v₁)) =
          -((a + c * m) - r) ^ 2 / (2 * (v₀ + c ^ 2 * v₁)) := by
      field_simp [hc, ne_of_gt hvsum]
      ring
    rw [hsqrt, hexp, mul_inv, inv_inv]
    have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
    field_simp [habs]

private theorem integrable_fin_gaussianDensity_prod :
    ∀ (k : ℕ) (r_in v_in : Fin k → ℝ),
      Integrable (fun y : Fin k → ℝ ↦ ∏ i : Fin k, gaussianDensity (r_in i) (v_in i) (y i)) := by
  intro k r_in v_in
  exact MeasureTheory.Integrable.fintype_prod fun i ↦ integrable_gaussianDensity (r_in i) (v_in i)

private theorem integral_fin_gaussianDensity_linear_mul :
    ∀ (k : ℕ) {r_f a₀ v_f : ℝ}, 0 < v_f → ∀ (C r_in v_in : Fin k → ℝ),
      (∀ i, 0 < v_in i) →
      (∫ y : Fin k → ℝ,
        gaussianDensity r_f v_f (a₀ + ∑ i : Fin k, C i * y i) *
          ∏ i : Fin k, gaussianDensity (r_in i) (v_in i) (y i)) =
        gaussianDensity r_f (v_f + ∑ i : Fin k, C i ^ 2 * v_in i)
          (a₀ + ∑ i : Fin k, C i * r_in i)
  | 0, r_f, a₀, v_f, hv_f, C, r_in, v_in, _ => by
    rw [MeasureTheory.integral_unique]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ ↦ Set.univ := by
        ext x
        simp
      have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        rw [huniv, MeasureTheory.volume_pi_pi]
        simp
      simp [Measure.real, h1]
    simp [hvol]
  | k + 1, r_f, a₀, v_f, hv_f, C, r_in, v_in, hv_in => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    let G : ℝ × (Fin k → ℝ) → ℝ := fun z ↦
      (gaussianDensity r_f v_f ((a₀ + C 0 * z.1) + ∑ j : Fin k, C j.succ * z.2 j) *
        ∏ j : Fin k, gaussianDensity (r_in j.succ) (v_in j.succ) (z.2 j)) *
        gaussianDensity (r_in 0) (v_in 0) z.1
    have hmeas : AEStronglyMeasurable G (volume.prod volume) := by
      refine Measurable.aestronglyMeasurable ?_
      have hm1 : Measurable (fun z : ℝ × (Fin k → ℝ) ↦
          gaussianDensity r_f v_f ((a₀ + C 0 * z.1) + ∑ j : Fin k, C j.succ * z.2 j)) := by
        refine (ProbabilityTheory.measurable_gaussianPDFReal r_f v_f.toNNReal).comp ?_
        fun_prop
      have hm2 : Measurable (fun z : ℝ × (Fin k → ℝ) ↦
          ∏ j : Fin k, gaussianDensity (r_in j.succ) (v_in j.succ) (z.2 j)) := by
        refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
        exact (ProbabilityTheory.measurable_gaussianPDFReal _ _).comp
          ((measurable_pi_apply j).comp measurable_snd)
      have hm3 : Measurable (fun z : ℝ × (Fin k → ℝ) ↦
          gaussianDensity (r_in 0) (v_in 0) z.1) :=
        (ProbabilityTheory.measurable_gaussianPDFReal _ _).comp measurable_fst
      exact (hm1.mul hm2).mul hm3
    have hdom : Integrable (fun z : ℝ × (Fin k → ℝ) ↦
        (Real.sqrt (2 * Real.pi * v_f))⁻¹ *
          (gaussianDensity (r_in 0) (v_in 0) z.1 *
            ∏ j : Fin k, gaussianDensity (r_in j.succ) (v_in j.succ) (z.2 j)))
        (volume.prod volume) := by
      refine Integrable.const_mul ?_ _
      exact (integrable_gaussianDensity (r_in 0) (v_in 0)).mul_prod
        (integrable_fin_gaussianDensity_prod k (fun j ↦ r_in j.succ) (fun j ↦ v_in j.succ))
    have hG_int : Integrable G (volume.prod volume) := by
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
      have h0 : 0 ≤ G z :=
        mul_nonneg (mul_nonneg (gaussianDensity_nonneg _ _ _)
          (Finset.prod_nonneg fun j _ ↦ gaussianDensity_nonneg _ _ _))
          (gaussianDensity_nonneg _ _ _)
      rw [Real.norm_of_nonneg h0]
      have hb : gaussianDensity r_f v_f ((a₀ + C 0 * z.1) + ∑ j : Fin k, C j.succ * z.2 j) ≤
          (Real.sqrt (2 * Real.pi * v_f))⁻¹ := gaussianDensity_le_inv_sqrt hv_f _
      have hp : 0 ≤ gaussianDensity (r_in 0) (v_in 0) z.1 *
          ∏ j : Fin k, gaussianDensity (r_in j.succ) (v_in j.succ) (z.2 j) :=
        mul_nonneg (gaussianDensity_nonneg _ _ _)
          (Finset.prod_nonneg fun j _ ↦ gaussianDensity_nonneg _ _ _)
      calc
        G z = gaussianDensity r_f v_f ((a₀ + C 0 * z.1) + ∑ j : Fin k, C j.succ * z.2 j) *
            (gaussianDensity (r_in 0) (v_in 0) z.1 *
              ∏ j : Fin k, gaussianDensity (r_in j.succ) (v_in j.succ) (z.2 j)) := by
          dsimp [G]
          ring
        _ ≤ (Real.sqrt (2 * Real.pi * v_f))⁻¹ *
            (gaussianDensity (r_in 0) (v_in 0) z.1 *
              ∏ j : Fin k, gaussianDensity (r_in j.succ) (v_in j.succ) (z.2 j)) :=
          mul_le_mul_of_nonneg_right hb hp
    have hcomp :
        (∫ y : Fin (k + 1) → ℝ,
          gaussianDensity r_f v_f (a₀ + ∑ i : Fin (k + 1), C i * y i) *
            ∏ i : Fin (k + 1), gaussianDensity (r_in i) (v_in i) (y i)) =
          ∫ z : ℝ × (Fin k → ℝ), G z ∂(volume.prod volume) := by
      rw [← hmp.integral_comp']
      congr 1 with z
      dsimp [G, e]
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same, Fin.insertNth_apply_above (Fin.succ_pos _), Fin.pred_succ]
      rw [← add_assoc, ← mul_assoc]
      exact mul_right_comm (_ : ℝ) _ _
    rw [hcomp, MeasureTheory.integral_prod G hG_int]
    have hinner : ∀ y₀ : ℝ,
        (∫ y' : Fin k → ℝ, G (y₀, y')) =
          gaussianDensity r_f (v_f + ∑ j : Fin k, C j.succ ^ 2 * v_in j.succ)
            ((a₀ + ∑ j : Fin k, C j.succ * r_in j.succ) + C 0 * y₀) *
            gaussianDensity (r_in 0) (v_in 0) y₀ := by
      intro y₀
      dsimp [G]
      rw [MeasureTheory.integral_mul_const,
        integral_fin_gaussianDensity_linear_mul k hv_f (fun j ↦ C j.succ)
          (fun j ↦ r_in j.succ) (fun j ↦ v_in j.succ) (fun j ↦ hv_in j.succ)]
      congr 2
      ring
    simp_rw [hinner]
    have hv_tail : 0 < v_f + ∑ j : Fin k, C j.succ ^ 2 * v_in j.succ :=
      add_pos_of_pos_of_nonneg hv_f (Finset.sum_nonneg fun j _ ↦ by
        exact mul_nonneg (sq_nonneg _) (le_of_lt (hv_in j.succ)))
    rw [integral_gaussianDensity_linear_mul hv_tail (hv_in 0)]
    congr 1
    · rw [Fin.sum_univ_succ]
      ring
    · rw [Fin.sum_univ_succ]
      ring

/-- Multi-variable linear-Gaussian Lebesgue marginalization integral over a finite index set `B`. -/
theorem integral_factor_marginal_gaussianDensity {β : Type*} (B : Finset β)
    {r_f a₀ v_f : ℝ} (hv_f : 0 < v_f) (C r_in v_in : β → ℝ)
    (hv_in : ∀ b ∈ B, 0 < v_in b) :
    (∫ y : B → ℝ,
      gaussianDensity r_f v_f (a₀ + ∑ b : B, C b.1 * y b) *
        ∏ b : B, gaussianDensity (r_in b.1) (v_in b.1) (y b)) =
      gaussianDensity r_f (v_f + ∑ b ∈ B, C b ^ 2 * v_in b)
        (a₀ + ∑ b ∈ B, C b * r_in b) := by
  let e : Fin B.card ≃ B := B.equivFin.symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e) volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : B ↦ ℝ) e
  rw [← hmp.integral_comp']
  have hrew :
      (∫ y : Fin B.card → ℝ,
        gaussianDensity r_f v_f
          (a₀ + ∑ b : B, C b.1 * (MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e y) b) *
          ∏ b : B, gaussianDensity (r_in b.1) (v_in b.1)
            ((MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e y) b)) =
        ∫ y : Fin B.card → ℝ,
          gaussianDensity r_f v_f (a₀ + ∑ i : Fin B.card, C (e i).1 * y i) *
            ∏ i : Fin B.card, gaussianDensity (r_in (e i).1) (v_in (e i).1) (y i) := by
    congr 1 with y
    have hsum :
        (∑ b : B, C b.1 * (MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e y) b) =
          ∑ i : Fin B.card, C (e i).1 * y i := by
      rw [← Equiv.sum_comp e (fun b : B ↦
        C b.1 * (MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e y) b)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    have hprod :
        (∏ b : B, gaussianDensity (r_in b.1) (v_in b.1)
          ((MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e y) b)) =
          ∏ i : Fin B.card, gaussianDensity (r_in (e i).1) (v_in (e i).1) (y i) := by
      rw [← Equiv.prod_comp e (fun b : B ↦
        gaussianDensity (r_in b.1) (v_in b.1)
          ((MeasurableEquiv.piCongrLeft (fun _ : B ↦ ℝ) e y) b))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rw [hsum, hprod]
  rw [hrew, integral_fin_gaussianDensity_linear_mul B.card hv_f (fun i ↦ C (e i).1)
    (fun i ↦ r_in (e i).1) (fun i ↦ v_in (e i).1) (fun i ↦ hv_in (e i).1 (e i).2)]
  have hvar :
      (∑ i : Fin B.card, C (e i).1 ^ 2 * v_in (e i).1) = ∑ b ∈ B, C b ^ 2 * v_in b := by
    rw [Equiv.sum_comp e (fun b : B ↦ C b.1 ^ 2 * v_in b.1),
      Finset.sum_coe_sort B (fun b ↦ C b ^ 2 * v_in b)]
  have hmean :
      (∑ i : Fin B.card, C (e i).1 * r_in (e i).1) = ∑ b ∈ B, C b * r_in b := by
    rw [Equiv.sum_comp e (fun b : B ↦ C b.1 * r_in b.1),
      Finset.sum_coe_sort B (fun b ↦ C b * r_in b)]
  rw [hvar, hmean]

/-- Output mean of a linear-Gaussian factor-to-variable belief propagation message. -/
def factorToVarMean {β : Type*} (r_f C_m : ℝ) (B : Finset β) (C r_in : β → ℝ) : ℝ :=
  C_m⁻¹ * (r_f - ∑ b ∈ B, C b * r_in b)

/-- Definitional unfolding of `factorToVarMean`. -/
theorem factorToVarMean_def {β : Type*} (r_f C_m : ℝ) (B : Finset β) (C r_in : β → ℝ) :
    factorToVarMean r_f C_m B C r_in = C_m⁻¹ * (r_f - ∑ b ∈ B, C b * r_in b) := by
  unfold factorToVarMean
  rfl

/-- Output variance of a linear-Gaussian factor-to-variable belief propagation message. -/
def factorToVarVariance {β : Type*} (v_f C_m : ℝ) (B : Finset β) (C v_in : β → ℝ) : ℝ :=
  (C_m ^ 2)⁻¹ * (v_f + ∑ b ∈ B, C b ^ 2 * v_in b)

/-- Definitional unfolding of `factorToVarVariance`. -/
theorem factorToVarVariance_def {β : Type*} (v_f C_m : ℝ) (B : Finset β) (C v_in : β → ℝ) :
    factorToVarVariance v_f C_m B C v_in =
      (C_m ^ 2)⁻¹ * (v_f + ∑ b ∈ B, C b ^ 2 * v_in b) := by
  unfold factorToVarVariance
  rfl

/-- Strict positivity of `factorToVarVariance` when `v_f > 0`, `C_m ≠ 0`, and all incoming
variances are strictly positive. -/
theorem factorToVarVariance_pos {β : Type*} {v_f C_m : ℝ} (hv_f : 0 < v_f) (hC_m : C_m ≠ 0)
    (B : Finset β) {C v_in : β → ℝ} (hv_in : ∀ b ∈ B, 0 < v_in b) :
    0 < factorToVarVariance v_f C_m B C v_in := by
  rw [factorToVarVariance_def]
  refine mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hC_m)) ?_
  exact add_pos_of_pos_of_nonneg hv_f (Finset.sum_nonneg fun b hb ↦
    mul_nonneg (sq_nonneg _) (le_of_lt (hv_in b hb)))

/-- Exact closed-form evaluation of the linear-Gaussian factor-to-variable marginalization
integral as `|C_m|⁻¹` times a one-dimensional Gaussian density in `x_m`. -/
theorem integral_factorToVar_eq_gaussianDensity {β : Type*} (B : Finset β)
    {r_f v_f C_m : ℝ} (hv_f : 0 < v_f) (hC_m : C_m ≠ 0) (C r_in v_in : β → ℝ)
    (hv_in : ∀ b ∈ B, 0 < v_in b) (x_m : ℝ) :
    (∫ y : B → ℝ,
      gaussianDensity r_f v_f (C_m * x_m + ∑ b : B, C b.1 * y b) *
        ∏ b : B, gaussianDensity (r_in b.1) (v_in b.1) (y b)) =
      |C_m|⁻¹ *
        gaussianDensity (factorToVarMean r_f C_m B C r_in)
          (factorToVarVariance v_f C_m B C v_in) x_m := by
  rw [integral_factor_marginal_gaussianDensity B hv_f C r_in v_in hv_in, add_comm (C_m * x_m)]
  have hv_tot : 0 < v_f + ∑ b ∈ B, C b ^ 2 * v_in b :=
    add_pos_of_pos_of_nonneg hv_f (Finset.sum_nonneg fun b hb ↦
      mul_nonneg (sq_nonneg _) (le_of_lt (hv_in b hb)))
  rw [gaussianDensity_add_mul hv_tot hC_m x_m, factorToVarMean_def, factorToVarVariance_def]

/-- Symmetric-argument form of `integral_factorToVar_eq_gaussianDensity` matching Eq. (7) and
Eq. (12) of the source (`N(r_f | C_m x_m + ∑ C_b y_b, v_f)`). -/
theorem integral_factorToVar_eq_gaussianDensity' {β : Type*} (B : Finset β)
    {r_f v_f C_m : ℝ} (hv_f : 0 < v_f) (hC_m : C_m ≠ 0) (C r_in v_in : β → ℝ)
    (hv_in : ∀ b ∈ B, 0 < v_in b) (x_m : ℝ) :
    (∫ y : B → ℝ,
      gaussianDensity (C_m * x_m + ∑ b : B, C b.1 * y b) v_f r_f *
        ∏ b : B, gaussianDensity (r_in b.1) (v_in b.1) (y b)) =
      |C_m|⁻¹ *
        gaussianDensity (factorToVarMean r_f C_m B C r_in)
          (factorToVarVariance v_f C_m B C v_in) x_m := by
  simp_rw [gaussianDensity_symm _ v_f r_f]
  exact integral_factorToVar_eq_gaussianDensity B hv_f hC_m C r_in v_in hv_in x_m

/-! ### 5. Counterexample for Unnegated Gaussian Formula -/

/-- Unnegated exponential Gaussian formula with `+ (x - μ)^2 / (2 * σ^2)` in the exponent. -/
def unnegatedGaussianFormula (μ σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((x - μ) ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `unnegatedGaussianFormula`. -/
theorem unnegatedGaussianFormula_def (μ σ x : ℝ) :
    unnegatedGaussianFormula μ σ x =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((x - μ) ^ 2 / (2 * σ ^ 2)) := by
  unfold unnegatedGaussianFormula
  rfl

/-- For `0 < σ`, `unnegatedGaussianFormula μ σ` is bounded below everywhere by the positive
constant `(σ * √(2 * π))⁻¹`. -/
theorem unnegatedGaussianFormula_ge {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (σ * Real.sqrt (2 * Real.pi))⁻¹ ≤ unnegatedGaussianFormula μ σ x := by
  rw [unnegatedGaussianFormula_def]
  have hc : 0 < (σ * Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  have hexp : 1 ≤ Real.exp ((x - μ) ^ 2 / (2 * σ ^ 2)) :=
    Real.one_le_exp (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp (le_of_lt hc)

/-- For `0 < σ`, `unnegatedGaussianFormula μ σ` attains its strict global minimum at the mean `μ`,
inverting the Gaussian MAP/WLS correspondence. -/
theorem unnegatedGaussianFormula_strict_lt {μ σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : x ≠ μ) :
    unnegatedGaussianFormula μ σ μ < unnegatedGaussianFormula μ σ x := by
  rw [unnegatedGaussianFormula_def, unnegatedGaussianFormula_def]
  have hc : 0 < (σ * Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  have hsq : 0 < (x - μ) ^ 2 / (2 * σ ^ 2) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (by positivity)
  have hexp : Real.exp ((μ - μ) ^ 2 / (2 * σ ^ 2)) < Real.exp ((x - μ) ^ 2 / (2 * σ ^ 2)) := by
    simpa using Real.exp_lt_exp.mpr hsq
  exact mul_lt_mul_of_pos_left hexp hc

/-- For `0 < σ`, `unnegatedGaussianFormula μ σ` is globally minimized at `μ`. -/
theorem isMinOn_unnegatedGaussianFormula {μ σ : ℝ} (hσ : 0 < σ) :
    IsMinOn (unnegatedGaussianFormula μ σ) Set.univ μ := by
  rw [isMinOn_iff]
  intro x _
  rw [unnegatedGaussianFormula_def, sub_self]
  simpa using unnegatedGaussianFormula_ge hσ x

/-- For `0 < σ`, `unnegatedGaussianFormula μ σ` has no global maximum anywhere on `ℝ`. -/
theorem not_isMaxOn_unnegatedGaussianFormula {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ¬ IsMaxOn (unnegatedGaussianFormula μ σ) Set.univ x := by
  intro hmax
  rw [isMaxOn_iff] at hmax
  have hc : 0 < (σ * Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  let y : ℝ := μ + |x - μ| + 1
  have hy_pos : 0 < y - μ := by
    have hnonneg : 0 ≤ |x - μ| := abs_nonneg _
    dsimp [y]
    linarith
  have hy_gt : |x - μ| < |y - μ| := by
    rw [abs_of_pos hy_pos]
    dsimp [y]
    linarith
  have hsq_lt : (x - μ) ^ 2 / (2 * σ ^ 2) < (y - μ) ^ 2 / (2 * σ ^ 2) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    nlinarith [sq_abs (x - μ), sq_abs (y - μ), abs_nonneg (x - μ), abs_nonneg (y - μ)]
  have hlt : unnegatedGaussianFormula μ σ x < unnegatedGaussianFormula μ σ y := by
    rw [unnegatedGaussianFormula_def, unnegatedGaussianFormula_def]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hsq_lt) hc
  exact not_le_of_gt hlt (hmax y (Set.mem_univ y))

/-- For `0 < σ`, `unnegatedGaussianFormula μ σ` is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_unnegatedGaussianFormula {μ σ : ℝ} (hσ : 0 < σ) :
    ¬ Integrable (unnegatedGaussianFormula μ σ) := by
  intro hf
  set c : ℝ := (σ * Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr (by positivity)))
  have hconst : Integrable (fun _ : ℝ ↦ c) := by
    refine hf.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx : c ≤ unnegatedGaussianFormula μ σ x := unnegatedGaussianFormula_ge hσ x
    rw [Real.norm_of_nonneg (le_of_lt hc)]
    exact hx
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (MeasureTheory.integrable_const_iff_isFiniteMeasure (ne_of_gt hc)).mp hconst
  have hne := MeasureTheory.measure_ne_top (volume : Measure ℝ) Set.univ
  simp at hne

end Papers.arxiv_1605_08336
