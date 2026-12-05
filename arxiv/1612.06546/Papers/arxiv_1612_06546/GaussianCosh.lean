module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashley Montanaro, "Quantum states cannot be
   transmitted efficiently classically", arXiv:1612.06546, https://arxiv.org/abs/1612.06546,
   DOI: https://doi.org/10.22331/q-2019-06-28-154. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_06546.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gaussian Relative-Entropy `cosh` Bound and Tools (Section 4)

This module proves Fact `claim:cosh` and the supporting Gaussian density, thin-shell concentration,
and conditional relative-entropy chain-rule tools used in Theorem `thm:gaussian`:

- `cosh_expect_ge_of_klDiv_lt` / `cosh_integral_ge_of_klDiv_lt` (**Fact `claim:cosh`**,
  `commcomp-v7.tex:470-475`): any probability measure `P` on `ℝ` with small KL divergence
  `D(P ‖ γ)` against the standard Gaussian satisfies `𝔼_{x ~ P}[cosh (α x + z)] ≥ exp (α² / 2) - ε`
  uniformly over `z ∈ ℝ` and `0 ≤ α ≤ α₀`.
- `gaussCorrelated_prod_eq_lintegral`: exact density of `gaussCorrelated N ζ` on measurable
  rectangles `A ×ˢ B`.
- `chiSquared_meas_ge_le` and `stdGaussN_thinShell_compl_le`: exponential thin-shell concentration
  for `stdGaussN N`.
- `condOn`, `klDiv_condOn`, `coordPairLaw`, and `sum_condKernel_klDiv_le`: KL chain rule along an
  orthonormal family `v : Fin m → EuclideanSpace ℝ (Fin N)`.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_1612_06546

/-! ### Fact `claim:cosh`: `cosh` expectation under small Gaussian relative entropy -/

private theorem one_le_cosh (z : ℝ) : 1 ≤ Real.cosh z := by
  rw [Real.cosh_eq]
  have hprod : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  have hsq : 0 ≤ (Real.exp z - Real.exp (-z)) ^ 2 := sq_nonneg _
  nlinarith [Real.exp_pos z, Real.exp_pos (-z)]

private theorem gaussianReal_zero_one_neg :
    (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
  have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1 : ℝ)
  have hfn : (fun x : ℝ => (-1 : ℝ) * x) = Neg.neg := by funext x; ring
  rw [hfn] at h
  convert h using 1
  simp

private theorem integral_cosh_gaussianReal (α : ℝ) :
    ∫ x, Real.cosh (α * x) ∂(gaussianReal 0 1) = Real.exp (α ^ 2 / 2) := by
  have h1 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) α
  have h2 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-α)
  have hm1 : ∫ x, Real.exp (α * x) ∂(gaussianReal 0 1) = Real.exp (α ^ 2 / 2) := by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) α
    simpa [mgf] using h
  have hm2 : ∫ x, Real.exp ((-α) * x) ∂(gaussianReal 0 1) = Real.exp (α ^ 2 / 2) := by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (-α)
    simpa [mgf] using h
  have heq : (fun x : ℝ => Real.cosh (α * x)) =
      fun x => (Real.exp (α * x) + Real.exp ((-α) * x)) / 2 := by
    funext x
    rw [Real.cosh_eq]
    ring_nf
  rw [heq, integral_div, integral_add h1 h2, hm1, hm2]
  ring

private theorem setIntegral_sinh_Icc_gaussianReal (α M : ℝ) :
    ∫ x in Set.Icc (-M) M, Real.sinh (α * x) ∂(gaussianReal 0 1) = 0 := by
  have hIcc : Neg.neg ⁻¹' Set.Icc (-M) M = Set.Icc (-M) M := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmeas : Measurable (Neg.neg : ℝ → ℝ) := measurable_neg
  have hmap : ∫ x in Set.Icc (-M) M, Real.sinh (α * x) ∂(gaussianReal 0 1) =
      ∫ x in Set.Icc (-M) M, Real.sinh (α * (-x)) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← gaussianReal_zero_one_neg]
    rw [setIntegral_map measurableSet_Icc (by fun_prop) hmeas.aemeasurable, hIcc]
  have hneg : ∫ x in Set.Icc (-M) M, Real.sinh (α * (-x)) ∂(gaussianReal 0 1) =
      -(∫ x in Set.Icc (-M) M, Real.sinh (α * x) ∂(gaussianReal 0 1)) := by
    have hf : (fun x : ℝ => Real.sinh (α * (-x))) = fun x => -Real.sinh (α * x) := by
      funext x
      rw [mul_neg, Real.sinh_neg]
    rw [hf, integral_neg]
  linarith

private theorem setIntegral_cosh_shift_ge (α z M : ℝ) :
    ∫ x in Set.Icc (-M) M, Real.cosh (α * x) ∂(gaussianReal 0 1) ≤
      ∫ x in Set.Icc (-M) M, Real.cosh (α * x + z) ∂(gaussianReal 0 1) := by
  have hcomp : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  have hint1 : IntegrableOn (fun x => Real.cosh (α * x) * Real.cosh z)
      (Set.Icc (-M) M) (gaussianReal 0 1) :=
    ContinuousOn.integrableOn_compact hcomp (by fun_prop : Continuous _).continuousOn
  have hint2 : IntegrableOn (fun x => Real.sinh (α * x) * Real.sinh z)
      (Set.Icc (-M) M) (gaussianReal 0 1) :=
    ContinuousOn.integrableOn_compact hcomp (by fun_prop : Continuous _).continuousOn
  have hadd :
      ∫ x in Set.Icc (-M) M, Real.cosh (α * x + z) ∂(gaussianReal 0 1) =
        Real.cosh z * ∫ x in Set.Icc (-M) M, Real.cosh (α * x) ∂(gaussianReal 0 1) := by
    have heq : (fun x => Real.cosh (α * x + z)) =
        fun x => Real.cosh (α * x) * Real.cosh z + Real.sinh (α * x) * Real.sinh z := by
      funext x; exact Real.cosh_add (α * x) z
    rw [heq, integral_add hint1 hint2, integral_mul_const, integral_mul_const,
      setIntegral_sinh_Icc_gaussianReal, zero_mul, add_zero, mul_comm]
  rw [hadd]
  have hnonneg : 0 ≤ ∫ x in Set.Icc (-M) M, Real.cosh (α * x) ∂(gaussianReal 0 1) :=
    setIntegral_nonneg measurableSet_Icc fun x _ => (Real.cosh_pos _).le
  nlinarith [one_le_cosh z]

private theorem gaussianReal_compl_Icc_le {M : ℝ} (hM : 0 ≤ M) :
    (gaussianReal 0 1).real (Set.Icc (-M) M)ᶜ ≤ 2 * Real.exp (1 / 2 - M) := by
  have h1 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1
  have h2 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1)
  have hm1 : ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 1
    simpa [mgf] using h
  have hm2 : ∫ x, Real.exp ((-1) * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (-1)
    simpa [mgf] using h
  have hdom : Integrable (fun x : ℝ => Real.exp (-M) * (Real.exp (1 * x) + Real.exp ((-1) * x)))
      (gaussianReal 0 1) := (h1.add h2).const_mul _
  have hle : (gaussianReal 0 1).real (Set.Icc (-M) M)ᶜ ≤
      ∫ x in (Set.Icc (-M) M)ᶜ,
        Real.exp (-M) * (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 1) := by
    have hc : ∫ _ in (Set.Icc (-M) M)ᶜ, (1 : ℝ) ∂(gaussianReal 0 1) =
        (gaussianReal 0 1).real (Set.Icc (-M) M)ᶜ := by simp
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hdom.integrableOn
      measurableSet_Icc.compl fun x hx => ?_
    have habs : M ≤ |x| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have hxneg : x < 0 := by linarith
        rw [abs_of_neg hxneg]
        linarith
      · exact (le_abs_self x).trans' hgt.le
    have hexp_abs : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0, one_mul]
        linarith [Real.exp_pos ((-1) * x)]
      · rw [abs_of_neg hx0, neg_one_mul]
        linarith [Real.exp_pos (1 * x)]
    calc
      (1 : ℝ) = Real.exp (-M) * Real.exp M := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp (-M) * Real.exp |x| := by gcongr
      _ ≤ Real.exp (-M) * (Real.exp (1 * x) + Real.exp ((-1) * x)) := by gcongr
  have hfull : ∫ x in (Set.Icc (-M) M)ᶜ,
        Real.exp (-M) * (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 1) ≤
      ∫ x, Real.exp (-M) * (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 1) :=
    setIntegral_le_integral hdom (.of_forall fun _ => by positivity)
  calc
    (gaussianReal 0 1).real (Set.Icc (-M) M)ᶜ
        ≤ ∫ x, Real.exp (-M) * (Real.exp (1 * x) + Real.exp ((-1) * x)) ∂(gaussianReal 0 1) :=
          hle.trans hfull
    _ = Real.exp (-M) * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by
          rw [integral_const_mul, integral_add h1 h2, hm1, hm2]
    _ = 2 * Real.exp (1 / 2 - M) := by
          rw [← two_mul, mul_comm (Real.exp (-M)), mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]

private theorem setIntegral_cosh_compl_Icc_le {α α₀ M : ℝ} (hα : 0 ≤ α) (hα₀ : α ≤ α₀)
    (hM : 0 ≤ M) :
    ∫ x in (Set.Icc (-M) M)ᶜ, Real.cosh (α * x) ∂(gaussianReal 0 1) ≤
      2 * Real.exp ((α₀ + 1) ^ 2 / 2 - M) := by
  have h1 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    (α₀ + 1)
  have h2 := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    (-(α₀ + 1))
  have hm1 : ∫ x, Real.exp ((α₀ + 1) * x) ∂(gaussianReal 0 1) = Real.exp ((α₀ + 1) ^ 2 / 2) := by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
      (α₀ + 1)
    simpa [mgf] using h
  have hm2 : ∫ x, Real.exp ((-(α₀ + 1)) * x) ∂(gaussianReal 0 1) =
      Real.exp ((α₀ + 1) ^ 2 / 2) := by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
      (-(α₀ + 1))
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    rw [show (-(α₀ + 1)) ^ 2 = (α₀ + 1) ^ 2 by ring] at h
    exact h
  have hdom : Integrable
      (fun x : ℝ => Real.exp (-M) * (Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x)))
      (gaussianReal 0 1) := (h1.add h2).const_mul _
  have hcosh_int : Integrable (fun x : ℝ => Real.cosh (α * x)) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ => Real.cosh (α * x)) =
        fun x => (Real.exp (α * x) + Real.exp ((-α) * x)) / 2 := by
      funext x; rw [Real.cosh_eq]; ring_nf
    rw [heq]
    exact ((ProbabilityTheory.integrable_exp_mul_gaussianReal α).add
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (-α))).div_const 2
  have hle :
      ∫ x in (Set.Icc (-M) M)ᶜ, Real.cosh (α * x) ∂(gaussianReal 0 1) ≤
        ∫ x in (Set.Icc (-M) M)ᶜ,
          Real.exp (-M) * (Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x))
          ∂(gaussianReal 0 1) := by
    refine setIntegral_mono_on hcosh_int.integrableOn hdom.integrableOn
      measurableSet_Icc.compl fun x hx => ?_
    have habs : M ≤ |x| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · have hxneg : x < 0 := by linarith
        rw [abs_of_neg hxneg]; linarith
      · exact (le_abs_self x).trans' hgt.le
    have hcosh_le : Real.cosh (α * x) ≤ Real.exp (α₀ * |x|) := by
      rw [Real.cosh_eq]
      have h1' : α * x ≤ α₀ * |x| := by
        calc
          α * x ≤ α * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hα
          _ ≤ α₀ * |x| := mul_le_mul_of_nonneg_right hα₀ (abs_nonneg x)
      have h2' : -(α * x) ≤ α₀ * |x| := by
        calc
          -(α * x) = α * (-x) := by ring
          _ ≤ α * |x| := mul_le_mul_of_nonneg_left (neg_le_abs x) hα
          _ ≤ α₀ * |x| := mul_le_mul_of_nonneg_right hα₀ (abs_nonneg x)
      linarith [Real.exp_le_exp.mpr h1', Real.exp_le_exp.mpr h2']
    have hexp_abs : Real.exp ((α₀ + 1) * |x|) ≤
        Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x) := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
        linarith [Real.exp_pos ((-(α₀ + 1)) * x)]
      · rw [abs_of_neg hx0]
        have : (α₀ + 1) * (-x) = (-(α₀ + 1)) * x := by ring
        rw [this]
        linarith [Real.exp_pos ((α₀ + 1) * x)]
    calc
      Real.cosh (α * x) ≤ Real.exp (α₀ * |x|) := hcosh_le
      _ = Real.exp (-M) * Real.exp (M + α₀ * |x|) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-M) * Real.exp ((α₀ + 1) * |x|) := by gcongr; linarith
      _ ≤ Real.exp (-M) * (Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x)) := by gcongr
  have hfull : ∫ x in (Set.Icc (-M) M)ᶜ,
        Real.exp (-M) * (Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x))
          ∂(gaussianReal 0 1) ≤
      ∫ x, Real.exp (-M) * (Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x))
          ∂(gaussianReal 0 1) :=
    setIntegral_le_integral hdom (.of_forall fun _ => by positivity)
  calc
    ∫ x in (Set.Icc (-M) M)ᶜ, Real.cosh (α * x) ∂(gaussianReal 0 1)
        ≤ ∫ x, Real.exp (-M) * (Real.exp ((α₀ + 1) * x) + Real.exp ((-(α₀ + 1)) * x))
            ∂(gaussianReal 0 1) := hle.trans hfull
    _ = Real.exp (-M) * (Real.exp ((α₀ + 1) ^ 2 / 2) + Real.exp ((α₀ + 1) ^ 2 / 2)) := by
          rw [integral_const_mul, integral_add h1 h2, hm1, hm2]
    _ = 2 * Real.exp ((α₀ + 1) ^ 2 / 2 - M) := by
          rw [← two_mul, mul_comm (Real.exp (-M)), mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]

private theorem cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  have hsub : Real.cosh b - Real.cosh a =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(b + a))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp b * Real.exp (-(b + a)) = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp a * Real.exp (-(b + a)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hf1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have hf2 : 0 ≤ 1 - Real.exp (-(b + a)) := by
    have : Real.exp (-(b + a)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_zero]
  linarith [mul_nonneg hf1 hf2]

/-- **Fact `claim:cosh` (Lebesgue-integral form)** (`commcomp-v7.tex:470-475`):
for all `ε, α₀ > 0`, there exists `δ > 0` such that for any probability measure `P` on `ℝ` with
`klDiv P (gaussianReal 0 1) < ENNReal.ofReal δ`, any `z ∈ ℝ`, and any `0 ≤ α ≤ α₀`,
`ENNReal.ofReal (exp (α² / 2) - ε) ≤ ∫⁻ x, ENNReal.ofReal (cosh (α x + z)) ∂P`. -/
theorem cosh_expect_ge_of_klDiv_lt {ε α₀ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ δ > 0, ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      InformationTheory.klDiv P (gaussianReal 0 1) < ENNReal.ofReal δ →
      ∀ (z α : ℝ), 0 ≤ α → α ≤ α₀ →
        ENNReal.ofReal (Real.exp (α ^ 2 / 2) - ε) ≤
          ∫⁻ x, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P := by
  let γ : Measure ℝ := gaussianReal 0 1
  let M : ℝ := max 1 (max (1 / 2 + Real.log 8) ((α₀ + 1) ^ 2 / 2 + Real.log (4 / ε)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hM_mass : 1 / 2 + Real.log 8 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_tail : (α₀ + 1) ^ 2 / 2 + Real.log (4 / ε) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  let R : ℝ := max 1 (α₀ ^ 2 / 2 + Real.log 4)
  have hR_lb : α₀ ^ 2 / 2 + Real.log 4 ≤ R := le_max_right _ _
  let K : ℝ := Real.cosh (2 * α₀ * M + R)
  have hK_pos : 0 < K := Real.cosh_pos _
  let δ : ℝ := min (1 / 8) ((ε / (4 * K)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  refine ⟨δ, hδ_pos, fun P _ hkl z α hα0 hα_le => ?_⟩
  have hγ_compl : γ.real (Set.Icc (-M) M)ᶜ ≤ 1 / 4 := by
    calc
      γ.real (Set.Icc (-M) M)ᶜ ≤ 2 * Real.exp (1 / 2 - M) := gaussianReal_compl_Icc_le hM0
      _ ≤ 2 * Real.exp (-Real.log 8) := by gcongr; linarith
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hγ_mass : 3 / 4 ≤ γ.real (Set.Icc (-M) M) := by
    have hcomp : γ.real (Set.Icc (-M) M)ᶜ = 1 - γ.real (Set.Icc (-M) M) := by
      rw [probReal_compl_eq_one_sub measurableSet_Icc]
    linarith
  have hpinsker (s : Set ℝ) (hs : MeasurableSet s) :
      |P.real s - γ.real s| ≤ Real.sqrt (δ / 2) := by
    have hp := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := P) (ν := γ) hs
    have hlt : ENNReal.ofReal (2 * (P.real s - γ.real s) ^ 2) ≤ ENNReal.ofReal δ :=
      hp.trans hkl.le
    have hsq : 2 * (P.real s - γ.real s) ^ 2 ≤ δ :=
      (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hlt
    have hsq' : (P.real s - γ.real s) ^ 2 ≤ δ / 2 := by linarith
    calc
      |P.real s - γ.real s| = Real.sqrt ((P.real s - γ.real s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (δ / 2) := Real.sqrt_le_sqrt hsq'
  by_cases hz : α₀ * M + R ≤ |z|
  · -- Large `|z|`: on `[-M, M]`, `cosh (α x + z) ≥ exp R / 2` and `P [-M, M] ≥ 1 / 2`.
    have hP_mass : 1 / 2 ≤ P.real (Set.Icc (-M) M) := by
      have hp := hpinsker (Set.Icc (-M) M) measurableSet_Icc
      have hsq : Real.sqrt (δ / 2) ≤ 1 / 4 := by
        have : δ / 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith [min_le_left (1 / 8 : ℝ) ((ε / (4 * K)) ^ 2)]
        calc
          Real.sqrt (δ / 2) ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
          _ = 1 / 4 := Real.sqrt_sq (by norm_num)
      linarith [(abs_le.mp hp).1]
    have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-M) M) :
        ENNReal.ofReal (Real.exp R / 2) ≤ ENNReal.ofReal (Real.cosh (α * x + z)) := by
      apply ENNReal.ofReal_le_ofReal
      have hx_abs : |x| ≤ M := abs_le.mpr hx
      have hαx : |α * x| ≤ α₀ * M := by
        rw [abs_mul, abs_of_nonneg hα0]
        exact mul_le_mul hα_le hx_abs (abs_nonneg x) hα₀.le
      have harg : R ≤ |α * x + z| := by
        have htri : |z| - |α * x| ≤ |α * x + z| := by
          have h := abs_sub_abs_le_abs_sub z (-(α * x))
          simpa [sub_neg_eq_add, add_comm] using h
        linarith
      rw [Real.cosh_eq]
      rcases le_or_gt 0 (α * x + z) with hpos | hneg
      · rw [abs_of_nonneg hpos] at harg
        linarith [Real.exp_le_exp.mpr harg, Real.exp_pos (-(α * x + z))]
      · rw [abs_of_neg hneg] at harg
        linarith [Real.exp_le_exp.mpr harg, Real.exp_pos (α * x + z)]
    have hlow : ENNReal.ofReal (Real.exp R / 2) * P (Set.Icc (-M) M) ≤
        ∫⁻ x, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P := by
      calc
        ENNReal.ofReal (Real.exp R / 2) * P (Set.Icc (-M) M)
            = ∫⁻ _ in Set.Icc (-M) M, ENNReal.ofReal (Real.exp R / 2) ∂P := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Set.Icc (-M) M, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P :=
              setLIntegral_mono' measurableSet_Icc hpoint
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P := setLIntegral_le_lintegral _ _
    have hP_eq : ENNReal.ofReal (P.real (Set.Icc (-M) M)) = P (Set.Icc (-M) M) :=
      ENNReal.ofReal_toReal (measure_ne_top P _)
    have hexp_ge : Real.exp (α ^ 2 / 2) - ε ≤ (Real.exp R / 2) * P.real (Set.Icc (-M) M) := by
      have hR4 : Real.exp (α₀ ^ 2 / 2) ≤ Real.exp R / 4 := by
        have h := Real.exp_le_exp.mpr hR_lb
        rw [Real.exp_add, Real.exp_log (by norm_num)] at h
        linarith
      have hαsq : Real.exp (α ^ 2 / 2) ≤ Real.exp (α₀ ^ 2 / 2) := by gcongr
      calc
        Real.exp (α ^ 2 / 2) - ε ≤ Real.exp (α₀ ^ 2 / 2) := by linarith
        _ ≤ Real.exp R / 4 := hR4
        _ = (Real.exp R / 2) * (1 / 2) := by ring
        _ ≤ (Real.exp R / 2) * P.real (Set.Icc (-M) M) := by gcongr
    calc
      ENNReal.ofReal (Real.exp (α ^ 2 / 2) - ε)
          ≤ ENNReal.ofReal ((Real.exp R / 2) * P.real (Set.Icc (-M) M)) :=
            ENNReal.ofReal_le_ofReal hexp_ge
      _ = ENNReal.ofReal (Real.exp R / 2) * P (Set.Icc (-M) M) := by
            rw [ENNReal.ofReal_mul (by positivity), hP_eq]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P := hlow
  · -- Small `|z|`: compare the bounded truncated function `f` under `P` and `γ` via Pinsker.
    push Not at hz
    let f : ℝ → ℝ := (Set.Icc (-M) M).indicator fun x => Real.cosh (α * x + z)
    have hf_meas : Measurable f :=
      (by fun_prop : Measurable fun x => Real.cosh (α * x + z)).indicator measurableSet_Icc
    have hf_nonneg (x : ℝ) : 0 ≤ f x :=
      Set.indicator_nonneg (fun _ _ => (Real.cosh_pos _).le) x
    have hf_le_K (x : ℝ) : f x ≤ K := by
      by_cases hx : x ∈ Set.Icc (-M) M
      · simp only [f, Set.indicator_of_mem hx, K]
        have hx_abs : |x| ≤ M := abs_le.mpr hx
        have harg : |α * x + z| ≤ 2 * α₀ * M + R := by
          have h1 : |α * x| ≤ α₀ * M := by
            rw [abs_mul, abs_of_nonneg hα0]
            exact mul_le_mul hα_le hx_abs (abs_nonneg x) hα₀.le
          have htri := abs_add_le (α * x) z
          linarith
        rw [← Real.cosh_abs (α * x + z)]
        exact cosh_mono_nonneg (abs_nonneg _) harg
      · simp only [f, Set.indicator_of_notMem hx]
        exact hK_pos.le
    have hf_le_cosh (x : ℝ) : f x ≤ Real.cosh (α * x + z) := by
      by_cases hx : x ∈ Set.Icc (-M) M
      · simp [f, hx]
      · simp only [f, Set.indicator_of_notMem hx]
        exact (Real.cosh_pos _).le
    have hf_int_P : Integrable f P :=
      Integrable.of_bound hf_meas.aestronglyMeasurable K
        (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]; exact hf_le_K x)
    have hf_int_γ : Integrable f γ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable K
        (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]; exact hf_le_K x)
    have hP_ac : P ≪ γ :=
      (InformationTheory.klDiv_ne_top_iff.mp (ne_top_of_lt (hkl.trans_le le_top))).1
    let g : ℝ → ℝ := fun x => (P.rnDeriv γ x).toReal
    have hg_meas : Measurable g := (Measure.measurable_rnDeriv P γ).ennreal_toReal
    have hg_int : Integrable g γ := Measure.integrable_toReal_rnDeriv
    have hgf_int : Integrable (fun x => g x * f x) γ := by
      refine Integrable.mono' (hg_int.const_mul K) (hg_meas.mul hf_meas).aestronglyMeasurable
        (.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (hf_nonneg x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_le_K x) ENNReal.toReal_nonneg
    have hP_eq_rn : ∫ x, f x ∂P = ∫ x, g x * f x ∂γ := by
      have h := MeasureTheory.setIntegral_toReal_rnDeriv_mul hP_ac (f := f) MeasurableSet.univ
      simpa [g] using h.symm
    let A : Set ℝ := {x | 1 ≤ g x}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hg_meas
    have htv : ∫ x, |g x - 1| ∂γ ≤ 2 * Real.sqrt (δ / 2) := by
      have h1 : Integrable (fun x => |g x - 1|) γ := (hg_int.sub (integrable_const 1)).abs
      rw [← integral_add_compl hA_meas h1]
      have hpos_int : ∫ x in A, |g x - 1| ∂γ = P.real A - γ.real A := by
        have heq : Set.EqOn (fun x => |g x - 1|) (fun x => g x - 1) A := fun x hx =>
          abs_of_nonneg (sub_nonneg.mpr hx)
        rw [setIntegral_congr_fun hA_meas heq,
          integral_sub hg_int.integrableOn (integrableOn_const (by simp))]
        have hPA : ∫ x in A, g x ∂γ = P.real A := by
          have h := MeasureTheory.setIntegral_toReal_rnDeriv_mul hP_ac
            (f := fun _ => (1 : ℝ)) hA_meas
          simpa [g] using h
        rw [hPA]
        simp
      have hneg_int : ∫ x in Aᶜ, |g x - 1| ∂γ = γ.real Aᶜ - P.real Aᶜ := by
        have heq : Set.EqOn (fun x => |g x - 1|) (fun x => 1 - g x) Aᶜ := fun x hx => by
          have hlt : g x < 1 := not_le.mp hx
          dsimp only
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        rw [setIntegral_congr_fun hA_meas.compl heq,
          integral_sub (integrableOn_const (by simp)) hg_int.integrableOn]
        have hPAc : ∫ x in Aᶜ, g x ∂γ = P.real Aᶜ := by
          have h := MeasureTheory.setIntegral_toReal_rnDeriv_mul hP_ac
            (f := fun _ => (1 : ℝ)) hA_meas.compl
          simpa [g] using h
        rw [hPAc]
        simp
      rw [hpos_int, hneg_int]
      have hp1 := (abs_le.mp (hpinsker A hA_meas)).2
      have hp2 := (abs_le.mp (hpinsker Aᶜ hA_meas.compl)).1
      linarith
    have hdiff : |∫ x, f x ∂P - ∫ x, f x ∂γ| ≤ ε / 2 := by
      rw [hP_eq_rn, ← integral_sub hgf_int hf_int_γ]
      have hfactor : (fun x => g x * f x - f x) = fun x => (g x - 1) * f x := by
        funext x; ring
      rw [hfactor]
      calc
        |∫ x, (g x - 1) * f x ∂γ|
            ≤ ∫ x, |(g x - 1) * f x| ∂γ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |g x - 1| * K ∂γ := by
              refine integral_mono (((hg_int.sub (integrable_const 1)).abs).mul_const K |>.mono'
                (by fun_prop) (.of_forall fun x => ?_))
                (((hg_int.sub (integrable_const 1)).abs).mul_const K) fun x => ?_
              · rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hf_nonneg x)]
                exact mul_le_mul_of_nonneg_left (hf_le_K x) (abs_nonneg _)
              · rw [abs_mul, abs_of_nonneg (hf_nonneg x)]
                exact mul_le_mul_of_nonneg_left (hf_le_K x) (abs_nonneg _)
        _ = K * ∫ x, |g x - 1| ∂γ := by rw [integral_mul_const, mul_comm]
        _ ≤ K * (2 * Real.sqrt (δ / 2)) := by gcongr
        _ ≤ ε / 2 := by
              have hδ2 : δ / 2 ≤ (ε / (4 * K)) ^ 2 := by
                have := min_le_right (1 / 8 : ℝ) ((ε / (4 * K)) ^ 2)
                linarith
              have hsq : Real.sqrt (δ / 2) ≤ ε / (4 * K) := by
                calc
                  Real.sqrt (δ / 2) ≤ Real.sqrt ((ε / (4 * K)) ^ 2) := Real.sqrt_le_sqrt hδ2
                  _ = ε / (4 * K) := Real.sqrt_sq (by positivity)
              calc
                K * (2 * Real.sqrt (δ / 2)) ≤ K * (2 * (ε / (4 * K))) := by gcongr
                _ = ε / 2 := by field_simp [hK_pos.ne']; ring
    have hγ_lb : Real.exp (α ^ 2 / 2) - ε / 2 ≤ ∫ x, f x ∂γ := by
      have hf_eq : ∫ x, f x ∂γ = ∫ x in Set.Icc (-M) M, Real.cosh (α * x + z) ∂γ :=
        integral_indicator measurableSet_Icc
      rw [hf_eq]
      have hcosh_int : Integrable (fun x : ℝ => Real.cosh (α * x)) γ := by
        have heq : (fun x : ℝ => Real.cosh (α * x)) =
            fun x => (Real.exp (α * x) + Real.exp ((-α) * x)) / 2 := by
          funext x; rw [Real.cosh_eq]; ring_nf
        rw [heq]
        exact ((ProbabilityTheory.integrable_exp_mul_gaussianReal α).add
          (ProbabilityTheory.integrable_exp_mul_gaussianReal (-α))).div_const 2
      have hsplit := integral_add_compl (s := Set.Icc (-M) M) measurableSet_Icc hcosh_int
      have htail : ∫ x in (Set.Icc (-M) M)ᶜ, Real.cosh (α * x) ∂γ ≤ ε / 2 := by
        calc
          ∫ x in (Set.Icc (-M) M)ᶜ, Real.cosh (α * x) ∂γ
              ≤ 2 * Real.exp ((α₀ + 1) ^ 2 / 2 - M) :=
                setIntegral_cosh_compl_Icc_le hα0 hα_le hM0
          _ ≤ 2 * Real.exp (-Real.log (4 / ε)) := by gcongr; linarith
          _ = ε / 2 := by
                rw [Real.exp_neg, Real.exp_log (by positivity)]
                field_simp [hε.ne']
                ring
      linarith [setIntegral_cosh_shift_ge α z M, integral_cosh_gaussianReal α]
    have hP_lb : Real.exp (α ^ 2 / 2) - ε ≤ ∫ x, f x ∂P := by
      linarith [(abs_le.mp hdiff).1]
    have hf_lint : ENNReal.ofReal (∫ x, f x ∂P) = ∫⁻ x, ENNReal.ofReal (f x) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hf_int_P (.of_forall hf_nonneg)
    calc
      ENNReal.ofReal (Real.exp (α ^ 2 / 2) - ε)
          ≤ ENNReal.ofReal (∫ x, f x ∂P) := ENNReal.ofReal_le_ofReal hP_lb
      _ = ∫⁻ x, ENNReal.ofReal (f x) ∂P := hf_lint
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.cosh (α * x + z)) ∂P :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf_le_cosh x)

/-- **Fact `claim:cosh` (Bochner-integral form)** (`commcomp-v7.tex:470-475`). -/
theorem cosh_integral_ge_of_klDiv_lt {ε α₀ : ℝ} (hε : 0 < ε) (hα₀ : 0 < α₀) :
    ∃ δ > 0, ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      InformationTheory.klDiv P (gaussianReal 0 1) < ENNReal.ofReal δ →
      ∀ (z α : ℝ), 0 ≤ α → α ≤ α₀ →
        Integrable (fun x => Real.cosh (α * x + z)) P →
        Real.exp (α ^ 2 / 2) - ε ≤ ∫ x, Real.cosh (α * x + z) ∂P := by
  obtain ⟨δ, hδ, hmain⟩ := cosh_expect_ge_of_klDiv_lt hε hα₀
  refine ⟨δ, hδ, fun P _ hkl z α hα0 hα_le hint => ?_⟩
  have h := hmain P hkl z α hα0 hα_le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => (Real.cosh_pos _).le)] at h
  have hint_nonneg : 0 ≤ ∫ x, Real.cosh (α * x + z) ∂P :=
    integral_nonneg fun _ => (Real.cosh_pos _).le
  exact (ENNReal.ofReal_le_ofReal_iff hint_nonneg).mp h

/-! ### Correlated Gaussian density and thin-shell concentration -/

/-- Exact density representation of `gaussCorrelated N ζ` on a measurable rectangle `A ×ˢ B` for
`|ζ| < 1`. -/
theorem gaussCorrelated_prod_eq_lintegral {N : ℕ} {ζ : ℝ} (hζ : |ζ| < 1)
    {A B : Set (EuclideanSpace ℝ (Fin N))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    gaussCorrelated N ζ (A ×ˢ B) =
      ∫⁻ x in A, ∫⁻ y in B,
        ENNReal.ofReal ((1 - ζ ^ 2) ^ (-(N : ℝ) / 2) *
          Real.exp ((2 * ζ * ⟪x, y⟫ - ζ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - ζ ^ 2))))
        ∂(stdGaussN N) ∂(stdGaussN N) := by
  let E := EuclideanSpace ℝ (Fin N)
  have h1ζ : 0 < 1 - ζ ^ 2 := by
    have hsq : ζ ^ 2 < 1 := by nlinarith [abs_lt.mp hζ]
    linarith
  set σ : ℝ := Real.sqrt (1 - ζ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1ζ
  have hσ_sq : σ ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt h1ζ.le
  have hfinrank : Module.finrank ℝ E = N := by simp [E]
  rw [gaussCorrelated_eq, Measure.map_apply (by fun_prop) (hA.prod hB),
    Measure.prod_apply ((by fun_prop : Measurable fun p : E × E => (p.1, ζ • p.1 + σ • p.2))
      (hA.prod hB))]
  have hslice (x : E) :
      (stdGaussN N) (Prod.mk x ⁻¹' ((fun p : E × E => (p.1, ζ • p.1 + σ • p.2)) ⁻¹' (A ×ˢ B))) =
        A.indicator (fun x => ((stdGaussN N).map (fun z => ζ • x + σ • z)) B) x := by
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      rw [Measure.map_apply (by fun_prop) hB]
      congr 1
      ext z
      simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hempty :
          Prod.mk x ⁻¹' ((fun p : E × E => (p.1, ζ • p.1 + σ • p.2)) ⁻¹' (A ×ˢ B)) = ∅ := by
        ext z; simp [hx]
      rw [hempty, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hA]
  refine setLIntegral_congr_fun hA fun x _ => ?_
  have hcomp : ((stdGaussN N).map (fun z : E => ζ • x + σ • z)) =
      ((stdGaussN N).map (σ • ·)).map (fun w => ζ • x + w) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hcomp, stdGaussN_eq,
    TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm E hσ_pos.ne']
  have hadd :
      (volume.withDensity fun w : E =>
          ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)))).map (fun w => ζ • x + w) =
        volume.withDensity fun y : E =>
          ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖y - ζ • x‖ ^ 2 / (2 * σ ^ 2))) := by
    let e : E ≃ᵐ E := MeasurableEquiv.addLeft (ζ • x)
    have hvol : (volume : Measure E).map e = volume :=
      (measurePreserving_add_left (volume : Measure E) (ζ • x)).map_eq
    have h := e.map_withDensity (volume : Measure E) fun w : E =>
      ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)))
    rw [hvol] at h
    change Measure.map (⇑e) _ = _
    rw [h]
    congr 1
    funext y
    have hy : e.symm y = y - ζ • x := by
      apply e.injective
      rw [e.apply_symm_apply]
      change y = ζ • x + (y - ζ • x)
      abel
    rw [hy]
  rw [hadd, withDensity_apply _ hB, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hB]
  refine setLIntegral_congr_fun hB fun y _ => ?_
  rw [hfinrank, Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hnorm_sub : ‖y - ζ • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ζ * ⟪x, y⟫ + ζ ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm]
    ring
  have hpow : (2 * Real.pi * (1 - ζ ^ 2)) ^ (-(N : ℝ) / 2) =
      (2 * Real.pi) ^ (-(N : ℝ) / 2) * (1 - ζ ^ 2) ^ (-(N : ℝ) / 2) :=
    Real.mul_rpow (by positivity) h1ζ.le
  rw [hσ_sq, hpow, hnorm_sub]
  have hexp :
      Real.exp (-‖y‖ ^ 2 / 2) *
          Real.exp ((2 * ζ * ⟪x, y⟫ - ζ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - ζ ^ 2))) =
        Real.exp (-(‖y‖ ^ 2 - 2 * ζ * ⟪x, y⟫ + ζ ^ 2 * ‖x‖ ^ 2) / (2 * (1 - ζ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [h1ζ.ne']
    ring
  calc
    (2 * Real.pi) ^ (-(N : ℝ) / 2) * (1 - ζ ^ 2) ^ (-(N : ℝ) / 2) *
        Real.exp (-(‖y‖ ^ 2 - 2 * ζ * ⟪x, y⟫ + ζ ^ 2 * ‖x‖ ^ 2) / (2 * (1 - ζ ^ 2)))
        = (2 * Real.pi) ^ (-(N : ℝ) / 2) * (1 - ζ ^ 2) ^ (-(N : ℝ) / 2) *
            (Real.exp (-‖y‖ ^ 2 / 2) *
              Real.exp ((2 * ζ * ⟪x, y⟫ - ζ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - ζ ^ 2)))) :=
          by rw [hexp]
    _ = (2 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) *
          ((1 - ζ ^ 2) ^ (-(N : ℝ) / 2) *
            Real.exp ((2 * ζ * ⟪x, y⟫ - ζ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - ζ ^ 2)))) :=
          by ring

/-- Elementary logarithm lower bound `log (1 - u) ≥ -u - 2 u²` for `0 ≤ u ≤ 1 / 2`. -/
theorem neg_sub_two_sq_le_log_one_sub {u : ℝ} (_hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hexp : Real.exp (-u - 2 * u ^ 2) ≤ 1 - u := by
    rw [show -u - 2 * u ^ 2 = -(u + 2 * u ^ 2) by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hpoly : 1 ≤ (1 - u) * (1 + (u + 2 * u ^ 2)) := by nlinarith
    have hadd := Real.add_one_le_exp (u + 2 * u ^ 2)
    nlinarith
  calc
    -u - 2 * u ^ 2 = Real.log (Real.exp (-u - 2 * u ^ 2)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 - u) := Real.log_le_log (Real.exp_pos _) hexp

/-- Elementary logarithm lower bound `u / (1 + u) ≤ log (1 + u)` for `0 ≤ u`. -/
theorem div_one_add_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have h := Real.add_one_le_exp (-(u / (1 + u)))
  have heq : -(u / (1 + u)) + 1 = (1 + u)⁻¹ := by
    field_simp [h1u.ne']; ring
  rw [heq, Real.exp_neg] at h
  have hle : Real.exp (u / (1 + u)) ≤ 1 + u := by
    rw [inv_le_inv₀ h1u (Real.exp_pos _)] at h
    exact h
  calc
    u / (1 + u) = Real.log (Real.exp (u / (1 + u))) := (Real.log_exp _).symm
    _ ≤ Real.log (1 + u) := Real.log_le_log (Real.exp_pos _) hle

/-- Chi-squared exponential Markov bound for `k ≥ 1` and `0 < t < 1 / 2`. -/
theorem chiSquared_meas_ge_le {k : ℕ} (hk : 0 < k) {t a : ℝ} (ht : 0 < t) (ht2 : t < 1 / 2) :
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real (Set.Ici a) ≤
      (1 - 2 * t) ^ (-(k : ℝ) / 2) * Real.exp (-t * a) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hchi_eq := TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk_pos
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have hint : Integrable (fun x : ℝ => Real.exp (t * x))
      (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) := by
    rw [hchi_eq]
    exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (by positivity) (by norm_num) ht2
  have hmgf : ∫ x, Real.exp (t * x) ∂(TauCeti.Probability.chiSquaredMeasure (k : ℝ)) =
      (1 - 2 * t) ^ (-(k : ℝ) / 2) := by
    have h := TauCeti.Probability.mgf_id_chiSquaredMeasure hk_pos.le (by linarith : t < 2⁻¹)
    simpa [mgf, neg_div] using h
  have hmarkov :
      Real.exp (t * a) * (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real (Set.Ici a) ≤
        ∫ x, Real.exp (t * x) ∂(TauCeti.Probability.chiSquaredMeasure (k : ℝ)) := by
    calc
      Real.exp (t * a) * (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real (Set.Ici a)
          = ∫ _ in Set.Ici a, Real.exp (t * a) ∂(TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
            by simp [mul_comm]
      _ ≤ ∫ x in Set.Ici a, Real.exp (t * x) ∂(TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
              measurableSet_Ici fun x hx => Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hx])
      _ ≤ ∫ x, Real.exp (t * x) ∂(TauCeti.Probability.chiSquaredMeasure (k : ℝ)) :=
            setIntegral_le_integral hint (.of_forall fun _ => (Real.exp_pos _).le)
  rw [hmgf] at hmarkov
  have hpos : 0 < Real.exp (t * a) := Real.exp_pos _
  rw [show -t * a = -(t * a) by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- Thin-shell concentration for `stdGaussN N`: for `0 < β₁ ≤ 1 / 4`,
`γ^N({x | ¬ ((1 - β₁) N ≤ ‖x‖² ≤ (1 + β₁) N)}) ≤ 2 exp (-β₁² N / 16)`. -/
theorem stdGaussN_thinShell_compl_le {N : ℕ} {β₁ : ℝ} (hβ1_pos : 0 < β₁) (hβ1_le : β₁ ≤ 1 / 4) :
    (stdGaussN N).real
        {x : EuclideanSpace ℝ (Fin N) |
          (1 - β₁) * (N : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (1 + β₁) * (N : ℝ)}ᶜ ≤
      2 * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hempty :
        {x : EuclideanSpace ℝ (Fin 0) |
          (1 - β₁) * ((0 : ℕ) : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (1 + β₁) * ((0 : ℕ) : ℝ)}ᶜ = ∅ := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hempty, measureReal_empty]
    positivity
  let E := EuclideanSpace ℝ (Fin N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfinrank : Module.finrank ℝ E = N := by simp [E]
  have hmap : (stdGaussN N).map (fun x : E => ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (N : ℝ) := by
    rw [stdGaussN_eq, TauCeti.Probability.stdGaussian_map_norm_sq E, hfinrank]
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (N : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hN_pos.le
  set S_hi : Set E := {x : E | (1 + β₁) * (N : ℝ) ≤ ‖x‖ ^ 2}
  set S_lo : Set E := {x : E | ‖x‖ ^ 2 ≤ (1 - β₁) * (N : ℝ)}
  have hsub :
      {x : E | (1 - β₁) * (N : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (1 + β₁) * (N : ℝ)}ᶜ ⊆ S_hi ∪ S_lo := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with hlo | hhi
    · exact Or.inr hlo.le
    · exact Or.inl hhi.le
  have hhi : (stdGaussN N).real S_hi ≤ Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) := by
    have hpre : (stdGaussN N).real S_hi =
        (TauCeti.Probability.chiSquaredMeasure (N : ℝ)).real (Set.Ici ((1 + β₁) * (N : ℝ))) := by
      simp only [Measure.real, ← hmap,
        Measure.map_apply (by fun_prop : Measurable fun x : E => ‖x‖ ^ 2) measurableSet_Ici]
      rfl
    rw [hpre]
    have hm := chiSquared_meas_ge_le hN (t := β₁ / 8) (a := (1 + β₁) * (N : ℝ))
      (by linarith) (by linarith)
    refine hm.trans ?_
    have h12t : 0 < 1 - 2 * (β₁ / 8) := by linarith
    rw [Real.rpow_def_of_pos h12t, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog := neg_sub_two_sq_le_log_one_sub (u := β₁ / 4) (by linarith) (by linarith)
    have h2eq : 1 - 2 * (β₁ / 8) = 1 - β₁ / 4 := by ring
    rw [h2eq]
    nlinarith
  have hlo : (stdGaussN N).real S_lo ≤ Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) := by
    have hpre : (stdGaussN N).real S_lo =
        (TauCeti.Probability.chiSquaredMeasure (N : ℝ)).real (Set.Iic ((1 - β₁) * (N : ℝ))) := by
      simp only [Measure.real, ← hmap,
        Measure.map_apply (by fun_prop : Measurable fun x : E => ‖x‖ ^ 2) measurableSet_Iic]
      rfl
    rw [hpre]
    let t : ℝ := -β₁ / 4
    have ht_neg : t < 0 := by dsimp only [t]; linarith
    have ht_lt : t < 1 / 2 := by linarith
    have hint : Integrable (fun x : ℝ => Real.exp (t * x))
        (TauCeti.Probability.chiSquaredMeasure (N : ℝ)) := by
      rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hN_pos]
      exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (by positivity) (by norm_num)
        ht_lt
    have hmgf : ∫ x, Real.exp (t * x) ∂(TauCeti.Probability.chiSquaredMeasure (N : ℝ)) =
        (1 - 2 * t) ^ (-(N : ℝ) / 2) := by
      have h := TauCeti.Probability.mgf_id_chiSquaredMeasure hN_pos.le (by linarith : t < 2⁻¹)
      simpa [mgf, neg_div] using h
    have hmarkov :
        Real.exp (t * ((1 - β₁) * (N : ℝ))) *
            (TauCeti.Probability.chiSquaredMeasure (N : ℝ)).real (Set.Iic ((1 - β₁) * (N : ℝ))) ≤
          (1 - 2 * t) ^ (-(N : ℝ) / 2) := by
      rw [← hmgf]
      calc
        Real.exp (t * ((1 - β₁) * (N : ℝ))) *
            (TauCeti.Probability.chiSquaredMeasure (N : ℝ)).real (Set.Iic ((1 - β₁) * (N : ℝ)))
            = ∫ _ in Set.Iic ((1 - β₁) * (N : ℝ)), Real.exp (t * ((1 - β₁) * (N : ℝ)))
                ∂(TauCeti.Probability.chiSquaredMeasure (N : ℝ)) := by simp [mul_comm]
        _ ≤ ∫ x in Set.Iic ((1 - β₁) * (N : ℝ)), Real.exp (t * x)
                ∂(TauCeti.Probability.chiSquaredMeasure (N : ℝ)) :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
                measurableSet_Iic fun x hx =>
                  Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iic.mp hx])
        _ ≤ ∫ x, Real.exp (t * x) ∂(TauCeti.Probability.chiSquaredMeasure (N : ℝ)) :=
              setIntegral_le_integral hint (.of_forall fun _ => (Real.exp_pos _).le)
    have hle : (TauCeti.Probability.chiSquaredMeasure (N : ℝ)).real
          (Set.Iic ((1 - β₁) * (N : ℝ))) ≤
        (1 - 2 * t) ^ (-(N : ℝ) / 2) * Real.exp (-(t * ((1 - β₁) * (N : ℝ)))) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    refine hle.trans ?_
    have h12t : 0 < 1 - 2 * t := by dsimp only [t]; linarith
    rw [Real.rpow_def_of_pos h12t, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog := div_one_add_le_log_one_add (u := β₁ / 2) (by linarith)
    have h2eq : 1 - 2 * t = 1 + β₁ / 2 := by dsimp only [t]; ring
    rw [h2eq]
    have hdiv : β₁ / 2 / (1 + β₁ / 2) ≥ β₁ / 2 - (β₁ / 2) ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by linarith)]
      nlinarith
    dsimp only [t]
    nlinarith
  calc
    (stdGaussN N).real
        {x : E | (1 - β₁) * (N : ℝ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (1 + β₁) * (N : ℝ)}ᶜ
        ≤ (stdGaussN N).real (S_hi ∪ S_lo) := measureReal_mono hsub
    _ ≤ (stdGaussN N).real S_hi + (stdGaussN N).real S_lo := measureReal_union_le S_hi S_lo
    _ ≤ Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) + Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) := add_le_add hhi hlo
    _ = 2 * Real.exp (-β₁ ^ 2 * (N : ℝ) / 16) := by ring

/-! ### Conditional measure KL divergence and coordinate chain rule -/

/-- Conditional probability measure `μ` restricted to a measurable set `s` of positive measure. -/
noncomputable def condOn {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    Measure α :=
  (μ s)⁻¹ • μ.restrict s

/-- Explicit formula for `condOn`. -/
theorem condOn_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    condOn μ s = (μ s)⁻¹ • μ.restrict s := by rfl

private theorem condOn_eq_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) :
    condOn μ s = μ.withDensity (fun x => (μ s)⁻¹ * s.indicator 1 x) := by
  ext t ht
  rw [condOn, smul_apply, Measure.restrict_apply ht, smul_eq_mul,
    withDensity_apply _ ht,
    show (1 : α → ℝ≥0∞) = fun _ => 1 from rfl,
    lintegral_const_mul _ (measurable_const.indicator hs),
    setLIntegral_indicator hs, setLIntegral_const, one_mul, Set.inter_comm]

/-- `condOn μ s` is a probability measure whenever `0 < μ.real s`. -/
theorem isProbabilityMeasure_condOn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs_pos : 0 < μ.real s) :
    IsProbabilityMeasure (condOn μ s) := by
  refine ⟨?_⟩
  have hne0 : μ s ≠ 0 := fun h => by simp [Measure.real, h] at hs_pos
  have hnetop : μ s ≠ ⊤ := measure_ne_top μ s
  rw [condOn, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel hne0 hnetop]

/-- Exact KL divergence of a conditioned probability measure `condOn μ s` against `μ`:
`klDiv (condOn μ s) μ = ENNReal.ofReal (-Real.log (μ.real s))`. -/
theorem klDiv_condOn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (hs_pos : 0 < μ.real s) :
    InformationTheory.klDiv (condOn μ s) μ = ENNReal.ofReal (-Real.log (μ.real s)) := by
  have : IsProbabilityMeasure (condOn μ s) := isProbabilityMeasure_condOn μ hs_pos
  have hnetop : μ s ≠ ⊤ := measure_ne_top μ s
  have hdens := condOn_eq_withDensity μ hs
  have hac : condOn μ s ≪ μ := by
    rw [hdens]; exact withDensity_absolutelyContinuous _ _
  have hrn : (condOn μ s).rnDeriv μ =ᵐ[μ] fun x => (μ s)⁻¹ * s.indicator 1 x := by
    rw [hdens]
    exact Measure.rnDeriv_withDensity μ (measurable_const.mul (measurable_const.indicator hs))
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr :
      ∫⁻ x, ENNReal.ofReal (klFun ((condOn μ s).rnDeriv μ x).toReal) ∂μ =
        ∫⁻ x, ENNReal.ofReal (klFun (((μ s)⁻¹ * s.indicator 1 x).toReal)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn] with x hx
    rw [hx]
  rw [hcongr, ← lintegral_add_compl _ hs]
  have hs_part :
      ∫⁻ x in s, ENNReal.ofReal (klFun (((μ s)⁻¹ * s.indicator 1 x).toReal)) ∂μ =
        ENNReal.ofReal (klFun (μ.real s)⁻¹) * μ s := by
    have hfun : ∀ x ∈ s,
        ENNReal.ofReal (klFun (((μ s)⁻¹ * s.indicator 1 x).toReal)) =
          ENNReal.ofReal (klFun (μ.real s)⁻¹) := fun x hx => by
      simp [Set.indicator_of_mem hx, Measure.real]
    rw [setLIntegral_congr_fun hs hfun, setLIntegral_const]
  have hsc_part :
      ∫⁻ x in sᶜ, ENNReal.ofReal (klFun (((μ s)⁻¹ * s.indicator 1 x).toReal)) ∂μ =
        ENNReal.ofReal 1 * μ sᶜ := by
    have hfun : ∀ x ∈ sᶜ,
        ENNReal.ofReal (klFun (((μ s)⁻¹ * s.indicator 1 x).toReal)) = ENNReal.ofReal 1 :=
      fun x hx => by simp [Set.indicator_of_notMem hx, klFun]
    rw [setLIntegral_congr_fun hs.compl hfun, setLIntegral_const]
  rw [hs_part, hsc_part, ← ENNReal.ofReal_toReal hnetop,
    ← ENNReal.ofReal_toReal (measure_ne_top μ sᶜ),
    ← ENNReal.ofReal_mul (klFun_nonneg (by positivity)),
    ← ENNReal.ofReal_mul zero_le_one,
    ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg (by positivity)) ENNReal.toReal_nonneg)
      (mul_nonneg zero_le_one ENNReal.toReal_nonneg)]
  congr 1
  change klFun (μ.real s)⁻¹ * μ.real s + 1 * μ.real sᶜ = -Real.log (μ.real s)
  rw [probReal_compl_eq_one_sub hs, klFun, Real.log_inv]
  field_simp [hs_pos.ne']
  ring

private def snocMeasEquiv (k : ℕ) : ((Fin k → ℝ) × ℝ) ≃ᵐ (Fin (k + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun u := (Fin.init u, u (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv u := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.init]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases
      (motive := fun i =>
        Measurable fun p : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 i)
      ?_ (fun j => ?_) i
    · have heq : (fun p : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 (Fin.last k)) =
          Prod.snd := by
        funext p; simp [Fin.snoc_last]
      rw [heq]
      exact measurable_snd
    · have heq : (fun p : (Fin k → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 j.castSucc) =
          fun p => p.1 j := by
        funext p; simp [Fin.snoc_castSucc]
      rw [heq]
      exact (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := by
    refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last k))
    refine measurable_pi_iff.mpr fun j => ?_
    simpa [Fin.init] using measurable_pi_apply j.castSucc

private theorem map_snocMeasEquiv_pi_gaussian (k : ℕ) :
    ((Measure.pi fun _ : Fin k => gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (snocMeasEquiv k) =
      Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1 := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (snocMeasEquiv k).measurable (MeasurableSet.univ_pi hs)]
  have hpre :
      (snocMeasEquiv k) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun j : Fin k => s j.castSucc)) ×ˢ (s (Fin.last k)) := by
    ext ⟨w, t⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, snocMeasEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      exact ⟨fun j => by simpa [Fin.snoc_castSucc] using h j.castSucc,
        by simpa [Fin.snoc_last] using h (Fin.last k)⟩
    · rintro ⟨hw, ht⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Fin.snoc_last] using ht
      · simpa [Fin.snoc_castSucc] using hw j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

/-- Coordinate projection map `x ↦ (⟪v_0, x⟫, …, ⟪v_{k-1}, x⟫)`. -/
noncomputable def coordProj {N m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin N))
    (k : ℕ) (hk : k ≤ m) : EuclideanSpace ℝ (Fin N) → (Fin k → ℝ) :=
  fun x j => ⟪v ⟨j.1, lt_of_lt_of_le j.2 hk⟩, x⟫

/-- Evaluation formula for `coordProj`. -/
theorem coordProj_apply {N m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin N))
    (k : ℕ) (hk : k ≤ m) (x : EuclideanSpace ℝ (Fin N)) (j : Fin k) :
    coordProj v k hk x j = ⟪v ⟨j.1, lt_of_lt_of_le j.2 hk⟩, x⟫ := by rfl

/-- Measurability of `coordProj`. -/
theorem measurable_coordProj {N m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin N))
    (k : ℕ) (hk : k ≤ m) : Measurable (coordProj v k hk) :=
  measurable_pi_iff.mpr fun _ => (Continuous.inner continuous_const continuous_id).measurable

private theorem stdGaussN_map_coordProj {N m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin N)}
    (hv : Orthonormal ℝ v) :
    (stdGaussN N).map (coordProj v m le_rfl) =
      Measure.pi fun _ : Fin m => gaussianReal 0 1 := by
  let E := EuclideanSpace ℝ (Fin N)
  have hmN : m ≤ N := by
    have h := hv.linearIndependent.fintype_card_le_finrank
    simpa [E] using h
  let s : Set (Fin N) := {i : Fin N | i.val < m}
  let vExt : Fin N → E := fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0
  have hvExt : Orthonormal ℝ (s.domRestrict vExt) := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · have hi' : i.val < m := hi
      simp only [Set.domRestrict_apply, vExt, hi', ↓reduceDIte]
      exact hv.1 ⟨i.val, hi'⟩
    · have hi' : i.val < m := hi
      have hj' : j.val < m := hj
      simp only [Set.domRestrict_apply, vExt, hi', hj', ↓reduceDIte]
      apply hv.2
      intro heq
      apply hij
      exact Subtype.ext (Fin.ext (congrArg (Fin.val (n := m)) heq))
  obtain ⟨b, hb⟩ := hvExt.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  have hbv (j : Fin m) : b ⟨j.1, lt_of_lt_of_le j.2 hmN⟩ = v j := by
    have hmem : (⟨j.1, lt_of_lt_of_le j.2 hmN⟩ : Fin N) ∈ s := j.2
    simpa [vExt, j.2] using hb ⟨j.1, lt_of_lt_of_le j.2 hmN⟩ hmem
  rw [stdGaussN_eq, ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (measurable_coordProj v m le_rfl) (by fun_prop)]
  have hcomp :
      (coordProj v m le_rfl ∘ fun x : Fin N → ℝ => ∑ i : Fin N, x i • b i) =
        fun x : Fin N → ℝ => fun j : Fin m => x ⟨j.1, lt_of_lt_of_le j.2 hmN⟩ := by
    funext x j
    simp only [Function.comp_apply, coordProj, ← hbv j, inner_sum, real_inner_smul_right]
    rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hmN⟩]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one]
    · intro i _ hi
      rw [b.orthonormal.2 (Ne.symm hi), mul_zero]
    · simp
  rw [hcomp]
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply
    (f := fun x : Fin N → ℝ => fun j : Fin m => x ⟨j.1, lt_of_lt_of_le j.2 hmN⟩)
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
    (MeasurableSet.univ_pi ht)]
  let tExt : Fin N → Set ℝ := fun i => if h : i.val < m then t ⟨i.val, h⟩ else Set.univ
  have hpre :
      (fun x : Fin N → ℝ => fun j : Fin m => x ⟨j.1, lt_of_lt_of_le j.2 hmN⟩) ⁻¹' (Set.univ.pi t) =
        Set.univ.pi tExt := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, tExt]
    constructor
    · intro h i
      by_cases hi : i.val < m
      · simpa [hi] using h ⟨i.val, hi⟩
      · simp [hi]
    · intro h j
      simpa [j.2] using h ⟨j.1, lt_of_lt_of_le j.2 hmN⟩
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ i : Fin N, (gaussianReal 0 1) (tExt i) =
      ∏ j : Fin m, (gaussianReal 0 1) (t j) := by
    let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.val < m
    rw [← Finset.prod_mul_prod_compl S]
    have hcomp1 : ∏ i ∈ Sᶜ, (gaussianReal 0 1) (tExt i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnot : ¬ (i.val < m) := by simpa [S] using hi
      simp [tExt, hnot]
    rw [hcomp1, mul_one]
    have hS : S = Finset.univ.image (Fin.castLE hmN) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hS, Finset.prod_image (fun a _ b _ h => Fin.castLE_injective hmN h)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [tExt, j.2]
  exact hprod

/-- Pair distribution of `(coordProj v j.1 x, ⟪v j, x⟫)` under `μ`. -/
noncomputable def coordPairLaw {N m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (v : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) : Measure ((Fin j.1 → ℝ) × ℝ) :=
  μ.map fun x => (coordProj v j.1 j.2.le x, ⟪v j, x⟫)

/-- Pushforward formula for `coordPairLaw`. -/
theorem coordPairLaw_eq {N m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (v : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    coordPairLaw μ v j = μ.map fun x => (coordProj v j.1 j.2.le x, ⟪v j, x⟫) := by rfl

/-- Measurability of the pair map `x ↦ (coordProj v j.1 x, ⟪v j, x⟫)`. -/
private theorem measurable_coordPair {N m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    Measurable fun x => (coordProj v j.1 j.2.le x, ⟪v j, x⟫) :=
  (measurable_coordProj v j.1 j.2.le).prodMk (by fun_prop)

/-- `coordPairLaw μ v j` is a probability measure whenever `μ` is. -/
instance isProbabilityMeasure_coordPairLaw {N m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ]
    (v : Fin m → EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    IsProbabilityMeasure (coordPairLaw μ v j) := by
  refine ⟨?_⟩
  rw [coordPairLaw, Measure.map_apply (measurable_coordPair v j) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- KL chain rule summed along an orthonormal family `v : Fin m → E`:
`∑ j : Fin m, ∫⁻ w, klDiv ((coordPairLaw μ v j).condKernel w) γ¹ ∂(coordPairLaw μ v j).fst ≤
  klDiv μ (stdGaussN N)`. -/
theorem sum_condKernel_klDiv_le {N m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μ] {v : Fin m → EuclideanSpace ℝ (Fin N)} (hv : Orthonormal ℝ v) :
    ∑ j : Fin m,
        ∫⁻ w, InformationTheory.klDiv ((coordPairLaw μ v j).condKernel w) (gaussianReal 0 1)
          ∂(coordPairLaw μ v j).fst ≤
      InformationTheory.klDiv μ (stdGaussN N) := by
  have hstep : ∀ k (hk : k ≤ m),
      (∑ j : Fin k,
          ∫⁻ w, InformationTheory.klDiv
              ((coordPairLaw μ v ⟨j.1, lt_of_lt_of_le j.2 hk⟩).condKernel w) (gaussianReal 0 1)
              ∂(coordPairLaw μ v ⟨j.1, lt_of_lt_of_le j.2 hk⟩).fst) =
        InformationTheory.klDiv (μ.map (coordProj v k hk))
          (Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have heq : μ.map (coordProj v 0 hk) = Measure.pi fun _ : Fin 0 => gaussianReal 0 1 := by
        have h1 : (μ.map (coordProj v 0 hk)) Set.univ = 1 := by
          rw [Measure.map_apply (measurable_coordProj v 0 hk) MeasurableSet.univ, Set.preimage_univ,
            measure_univ]
        ext s _
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · have huniv : s = Set.univ := by
            ext y; simp [Subsingleton.elim y x, hx]
          rw [huniv, h1, measure_univ]
      rw [heq, klDiv_self]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      let j : Fin m := ⟨k, hk⟩
      let ρ := coordPairLaw μ v j
      have : IsProbabilityMeasure ρ := isProbabilityMeasure_coordPairLaw μ v j
      have hfst : ρ.fst = μ.map (coordProj v k (Nat.le_of_succ_le hk)) := by
        dsimp only [ρ]
        rw [Measure.fst, coordPairLaw, Measure.map_map measurable_fst (measurable_coordPair v j)]
        rfl
      have hsnoc : ρ.map (snocMeasEquiv k) = μ.map (coordProj v (k + 1) hk) := by
        dsimp only [ρ]
        rw [coordPairLaw, Measure.map_map (snocMeasEquiv k).measurable (measurable_coordPair v j)]
        congr 1
        funext x
        ext i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simp [snocMeasEquiv, coordProj, Fin.snoc_last, j]
        · simp [snocMeasEquiv, coordProj, Fin.snoc_castSucc]
      have hkl_eq :
          InformationTheory.klDiv (μ.map (coordProj v (k + 1) hk))
              (Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1) =
            InformationTheory.klDiv ρ
              ((Measure.pi fun _ : Fin k => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        apply le_antisymm
        · rw [← hsnoc, ← map_snocMeasEquiv_pi_gaussian k]
          exact InformationTheory.klDiv_map_le _ _ (snocMeasEquiv k).measurable
        · have h1 : (μ.map (coordProj v (k + 1) hk)).map (snocMeasEquiv k).symm = ρ := by
            rw [← hsnoc, Measure.map_map (snocMeasEquiv k).symm.measurable
              (snocMeasEquiv k).measurable]
            simp
          have h2 : (Measure.pi fun _ : Fin (k + 1) => gaussianReal 0 1).map
              (snocMeasEquiv k).symm =
              (Measure.pi fun _ : Fin k => gaussianReal 0 1).prod (gaussianReal 0 1) := by
            rw [← map_snocMeasEquiv_pi_gaussian k,
              Measure.map_map (snocMeasEquiv k).symm.measurable (snocMeasEquiv k).measurable]
            simp
          rw [← h1, ← h2]
          exact InformationTheory.klDiv_map_le _ _ (snocMeasEquiv k).symm.measurable
      rw [hkl_eq]
      have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
      have hprod : (Measure.pi fun _ : Fin k => gaussianReal 0 1) ⊗ₘ
          ProbabilityTheory.Kernel.const (Fin k → ℝ) (gaussianReal 0 1) =
          (Measure.pi fun _ : Fin k => gaussianReal 0 1).prod (gaussianReal 0 1) :=
        Measure.compProd_const
      rw [← hdis, ← hprod, TauCeti.klDiv_compProd_eq_add_lintegral, hfst]
      simp [j, ρ]
  rw [hstep m le_rfl, ← stdGaussN_map_coordProj hv]
  exact InformationTheory.klDiv_map_le _ _ (measurable_coordProj v m le_rfl)

/-- Projection of a vector onto the span of an orthonormal family `v : Fin m → E` expands as
`∑ j, ⟪v j, y⟫ • v j`. -/
theorem starProjection_span_orthonormal {N m : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin N)} (hv : Orthonormal ℝ v)
    (y : EuclideanSpace ℝ (Fin N)) :
    (Submodule.span ℝ (Set.range v)).starProjection y = ∑ j : Fin m, ⟪v j, y⟫ • v j := by
  let W := Submodule.span ℝ (Set.range v)
  have hmem : ∑ j : Fin m, ⟪v j, y⟫ • v j ∈ W :=
    Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : y - ∑ j : Fin m, ⟪v j, y⟫ • v j ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [inner_sub_right, inner_sum]
      simp_rw [real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow, mul_one, sub_self]
      · intro j _ hji
        rw [hv.2 (Ne.symm hji), mul_zero]
      · simp
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have heq := Submodule.starProjection_eq_self_iff.mpr hmem
  have hzero : W.starProjection (y - ∑ j : Fin m, ⟪v j, y⟫ • v j) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_starProjection W).symm ▸ horth)
  rw [map_sub, heq] at hzero
  exact sub_eq_zero.mp hzero

end Papers.arxiv_1612_06546
