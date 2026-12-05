module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty, "On
   the Generalizations of Br\"{u}ck Conjecture", arXiv:1608.02543,
   https://arxiv.org/abs/1608.02543, DOI: https://doi.org/10.4134/CKMS.2016.31.2.311. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02543.CountingDefs
public import Papers.arxiv_1608_02543.DiffPolyDefs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers
import Papers.arxiv_1608_02543.SpecialFuncHelpers

/-!
# Examples 1.4–1.6: Differential Polynomials with Logistic Functions (Part A)

Formalizes Examples 1.4 and 1.5 showing inequality `(1.9)` is not necessary in Theorem 1.1,
together with an explicit point-evaluation disproof of the literal Example 1.6 identity.

## Main declarations

* `ex1_4`: `f = exp z / (exp z + 1)`, `P[f] = f^2`, `Q[f] = f - f'`.
* `ex1_5`: `f = (exp z + 1)⁻¹`, `P[f] = f^2 - f^3`, `Q[f] = -f f'`.
* `ex1_6_disproof`: explicit disproof of the literal Example 1.6 identity and `1`-sharing claim
  at `z₀ = Complex.log (-1 / 2)`.

## Source correspondence

* `main.tex`, Section 1 (lines 145–148).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-- Formalization of Example 1.4 (`\label{ex1.4}`, `main.tex:146`). -/
theorem ex1_4 :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z / (Complex.exp z + 1)
    let P : MvPolynomial (Fin 2) (ℂ → ℂ) := MvPolynomial.X 0 ^ 2
    let Q : MvPolynomial (Fin 2) (ℂ → ℂ) := MvPolynomial.X 0 - MvPolynomial.X 1
    NonConstantMeromorphic f ∧
      IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧ ContainsDeriv Q ∧
      evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q f) ∧
      (fun z ↦ (evalDiffPoly Q f z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun _ ↦ 1) ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
        ∀ S : ℝ → ℝ, IsSmallErrorMeas (evalDiffPoly Q f) S →
          ¬ ∀ r ∈ I,
            4 * truncatedLogCounting f ⊤ r +
              truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
              2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
              truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ))) 0 r +
              reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ)))
                (fun z ↦ evalDiffPoly P f z / (1 : ℂ)) 0 0 r <
              lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
  intro f P Q
  have hf_nonconst : NonConstantMeromorphic f := nonConstantMeromorphic_exp_div_exp_add_one
  have hf_mero : Meromorphic f := hf_nonconst.meromorphic
  have h0_ne : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have heq : evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    simp only [P, Q, evalDiffPoly_pow, evalDiffPoly_sub, evalDiffPoly_X, Fin.val_zero,
      Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one]
    dsimp only [f]
    rw [(hasDerivAt_exp_div_exp_add_one hz).deriv]
    ring
  have hevalP0 : evalDiffPoly P f 0 = 1 / 4 := by
    simp [P, evalDiffPoly_pow, evalDiffPoly_X, f]
    norm_num
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have h := hevalP0
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
    have hP0 := hevalP0
    have hev : evalDiffPoly P f =ᶠ[𝓝 0] evalDiffPoly Q f := by
      have hopen : IsOpen {z : ℂ | Complex.exp z + 1 ≠ 0} :=
        isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
      filter_upwards [hopen.mem_nhds h0_ne] with z hz
      simp only [P, Q, evalDiffPoly_pow, evalDiffPoly_sub, evalDiffPoly_X, Fin.val_zero,
        Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one]
      dsimp only [f]
      rw [(hasDerivAt_exp_div_exp_add_one hz).deriv]
      ring
    have hz0 := hev.eq_of_nhds
    rw [h0, evalDiffPoly_zero, hevalP0] at hz0
    norm_num at hz0
  have hP_map : P = MvPolynomial.map constPolyHom (MvPolynomial.X 0 ^ 2) := by
    simp [P, MvPolynomial.map_X]
  have hQ_map : Q = MvPolynomial.map constPolyHom (MvPolynomial.X 0 - MvPolynomial.X 1) := by
    simp [Q, MvPolynomial.map_X]
  have hP_sc := hP_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hP_map ▸ hP_ne0)
  have hQ_sc := hQ_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hQ_map ▸ hQ_ne0)
  have hQ_deriv : ContainsDeriv Q := by
    rw [containsDeriv_iff]
    refine ⟨Finsupp.single 1 1, ?_, 1, by simp, by simp⟩
    rw [MvPolynomial.mem_support_iff]
    have h1 : (Q.coeff (Finsupp.single 1 1)) 0 = -1 := by
      simp [Q, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
    intro h0
    have h2 := congr_fun h0 0
    rw [h1] at h2
    norm_num at h2
  have hP_mero : Meromorphic (evalDiffPoly P f) := by
    rw [show evalDiffPoly P f = fun z ↦ f z ^ 2 by
      ext z; simp [P, evalDiffPoly_pow, evalDiffPoly_X]]
    exact fun z ↦ (hf_mero z).pow 2
  have hPa_ne_top : meromorphicOrderAt (fun w ↦ evalDiffPoly P f w - 1) 0 ≠ ⊤ := by
    have han : AnalyticAt ℂ (fun w ↦ evalDiffPoly P f w - 1) 0 := by
      rw [show (fun w ↦ evalDiffPoly P f w - 1) = fun w ↦ f w ^ 2 - 1 by
        ext w; simp [P, evalDiffPoly_pow, evalDiffPoly_X]]
      have hfa : AnalyticAt ℂ f 0 :=
        (Complex.differentiable_exp.analyticAt 0).div
          ((Complex.differentiable_exp.analyticAt 0).add analyticAt_const) h0_ne
      exact (hfa.pow 2).sub analyticAt_const
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by rw [hevalP0]; norm_num)]
    simp
  have hshare := shareValueCM_of_eventuallyEq heq (1 : ℂ)
  have hratio := codiscrete_div_eq_one_of_eq hP_mero (Meromorphic.const 1) hPa_ne_top heq
  have hineq : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
      ∀ S : ℝ → ℝ, IsSmallErrorMeas (evalDiffPoly Q f) S →
        ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r +
            truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
            2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
            truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ))) 0 r +
            reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ)))
              (fun z ↦ evalDiffPoly P f z / (1 : ℂ)) 0 0 r <
            lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
    refine not_ineq_1_9_of_bounds (fun r hr ↦ ?_) ?_
    · rw [truncatedLogCounting_exp_div_exp_add_one_eq]
      exact logCounting_inv_exp_add_one_ge hr
    · obtain ⟨C, hC⟩ := characteristic_exp_div_exp_add_one_le
      refine ⟨2 * C, fun r hr ↦ ?_⟩
      rw [characteristic_congr_codiscrete heq.symm (by linarith)]
      have hPfun : evalDiffPoly P f = f ^ 2 := by
        ext z; simp [P, evalDiffPoly_pow, evalDiffPoly_X]
      rw [hPfun, characteristic_pow_top hf_mero]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
      have hcr : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr
      have hrpi : 0 ≤ r / Real.pi := div_nonneg (zero_le_one.trans hr) Real.pi_pos.le
      have hdiv : 4 * r / Real.pi = 4 * (r / Real.pi) := by ring
      linarith [hC r hr, hrpi, hdiv]
  exact ⟨hf_nonconst, hP_sc, hQ_sc, hQ_deriv, heq, hshare, hratio, hineq⟩

/-- Formalization of Example 1.5 (`\label{ex1.5}`, `main.tex:147`). -/
theorem ex1_5 :
    let f : ℂ → ℂ := fun z ↦ 1 / (Complex.exp z + 1)
    let P : MvPolynomial (Fin 2) (ℂ → ℂ) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3
    let Q : MvPolynomial (Fin 2) (ℂ → ℂ) := -(MvPolynomial.X 0 * MvPolynomial.X 1)
    NonConstantMeromorphic f ∧
      IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧ ContainsDeriv Q ∧
      evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f ∧
      ShareValueCM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q f) ∧
      (fun z ↦ (evalDiffPoly Q f z - 1) / (evalDiffPoly P f z - 1)) =ᶠ[codiscrete ℂ]
        (fun _ ↦ 1) ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
        ∀ S : ℝ → ℝ, IsSmallErrorMeas (evalDiffPoly Q f) S →
          ¬ ∀ r ∈ I,
            4 * truncatedLogCounting f ⊤ r +
              truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
              2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
              truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ))) 0 r +
              reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ)))
                (fun z ↦ evalDiffPoly P f z / (1 : ℂ)) 0 0 r <
              lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
  intro f P Q
  have hf_eq : f = fun z ↦ (Complex.exp z + 1)⁻¹ := funext fun z ↦ one_div _
  have hf_nonconst : NonConstantMeromorphic f := by
    simpa only [← hf_eq] using nonConstantMeromorphic_inv_exp_add_one
  have hf_mero : Meromorphic f := hf_nonconst.meromorphic
  have h0_ne : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have heq : evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    simp only [P, Q, evalDiffPoly_sub, evalDiffPoly_neg, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, hf_eq,
      (hasDerivAt_inv_exp_add_one hz).deriv]
    ring
  have hevalP0 : evalDiffPoly P f 0 = 1 / 8 := by
    simp [P, evalDiffPoly_sub, evalDiffPoly_pow, evalDiffPoly_X, f]
    norm_num
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have h := hevalP0
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
    have hopen : IsOpen {z : ℂ | Complex.exp z + 1 ≠ 0} :=
      isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
    have hev : evalDiffPoly P f =ᶠ[𝓝 0] evalDiffPoly Q f := by
      filter_upwards [hopen.mem_nhds h0_ne] with z hz
      simp only [P, Q, evalDiffPoly_sub, evalDiffPoly_neg, evalDiffPoly_mul, evalDiffPoly_pow,
        evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, hf_eq,
        (hasDerivAt_inv_exp_add_one hz).deriv]
      ring
    have hz0 := hev.eq_of_nhds
    rw [h0, evalDiffPoly_zero, hevalP0] at hz0
    norm_num at hz0
  have hP_map :
      P = MvPolynomial.map constPolyHom (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 ^ 3) := by
    simp [P, MvPolynomial.map_X]
  have hQ_map : Q = MvPolynomial.map constPolyHom (-(MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    simp [Q, MvPolynomial.map_X]
  have hP_sc := hP_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hP_map ▸ hP_ne0)
  have hQ_sc := hQ_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hQ_map ▸ hQ_ne0)
  have hQ_deriv : ContainsDeriv Q := by
    rw [containsDeriv_iff]
    refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1, ?_, 1, by simp, by simp⟩
    rw [MvPolynomial.mem_support_iff]
    have h1 : (Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) 0 = -1 := by
      have hqm : Q = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-1) := by
        simp [Q, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      rw [hqm, MvPolynomial.coeff_monomial]
      simp
    intro h0
    have h2 := congr_fun h0 0
    rw [h1] at h2
    norm_num at h2
  have hP_mero : Meromorphic (evalDiffPoly P f) := by
    rw [show evalDiffPoly P f = fun z ↦ f z ^ 2 - f z ^ 3 by
      ext z; simp [P, evalDiffPoly_sub, evalDiffPoly_pow, evalDiffPoly_X]]
    exact Meromorphic.sub (fun z ↦ (hf_mero z).pow 2) (fun z ↦ (hf_mero z).pow 3)
  have hPa_ne_top : meromorphicOrderAt (fun w ↦ evalDiffPoly P f w - 1) 0 ≠ ⊤ := by
    have han : AnalyticAt ℂ (fun w ↦ evalDiffPoly P f w - 1) 0 := by
      rw [show (fun w ↦ evalDiffPoly P f w - 1) = fun w ↦ f w ^ 2 - f w ^ 3 - 1 by
        ext w; simp [P, evalDiffPoly_sub, evalDiffPoly_pow, evalDiffPoly_X]]
      have hfa := (analyticAt_const (v := (1 : ℂ)) (x := (0 : ℂ))).div
        ((Complex.differentiable_exp.analyticAt 0).add analyticAt_const) h0_ne
      exact ((hfa.pow 2).sub (hfa.pow 3)).sub analyticAt_const
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by rw [hevalP0]; norm_num)]
    simp
  have hshare := shareValueCM_of_eventuallyEq heq (1 : ℂ)
  have hratio := codiscrete_div_eq_one_of_eq hP_mero (Meromorphic.const 1) hPa_ne_top heq
  have hineq : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
      ∀ S : ℝ → ℝ, IsSmallErrorMeas (evalDiffPoly Q f) S →
        ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r +
            truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
            2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
            truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ))) 0 r +
            reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / (1 : ℂ)))
              (fun z ↦ evalDiffPoly P f z / (1 : ℂ)) 0 0 r <
            lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
    refine not_ineq_1_9_of_bounds (fun r hr ↦ ?_) ?_
    · rw [hf_eq, truncatedLogCounting_inv_exp_add_one_eq]
      exact logCounting_inv_exp_add_one_ge hr
    · obtain ⟨C, hC⟩ := characteristic_inv_exp_add_one_le
      refine ⟨3 * C + Real.log 2, fun r hr ↦ ?_⟩
      rw [characteristic_congr_codiscrete heq.symm (by linarith)]
      have hPfun : evalDiffPoly P f = f ^ 2 * (1 - f) := by
        ext z
        simp only [P, evalDiffPoly_sub, evalDiffPoly_pow, evalDiffPoly_X, Fin.val_zero,
          iteratedDeriv_zero, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
        ring
      rw [hPfun]
      have hm1 : Meromorphic (f ^ 2) := fun z ↦ (hf_mero z).pow 2
      have hm2 : Meromorphic (1 - f) := (Meromorphic.const 1).sub hf_mero
      have ho1 : ∀ z, meromorphicOrderAt (f ^ 2) z ≠ ⊤ := fun z ↦ by
        rw [meromorphicOrderAt_pow (hf_mero z)]
        have hnz : meromorphicOrderAt f z ≠ ⊤ := by
          rw [show f = (fun w : ℂ ↦ Complex.exp w + 1)⁻¹ from hf_eq, meromorphicOrderAt_inv]
          have han : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp w + 1) z :=
            (Complex.differentiable_exp.analyticAt z).add analyticAt_const
          rw [han.meromorphicOrderAt_eq]
          by_cases h0 : Complex.exp z + 1 = 0
          · have hd : deriv (fun w : ℂ ↦ Complex.exp w + 1) z ≠ 0 := by
              have hhas := (Complex.hasDerivAt_exp z).fun_add (hasDerivAt_const z 1)
              rw [hhas.deriv, add_zero]
              intro hexp
              rw [hexp, zero_add] at h0
              exact one_ne_zero h0
            rw [han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd]
            simp
          · rw [han.analyticOrderAt_eq_zero.mpr h0]
            simp
        cases h : meromorphicOrderAt f z with
        | top => exact absurd h hnz
        | coe n => exact WithTop.mul_ne_top (by simp) WithTop.coe_ne_top
      have ho2 : ∀ z, meromorphicOrderAt (1 - f) z ≠ ⊤ := fun z ↦ by
        have hne : (1 : ℂ) - f 0 ≠ 0 := by simp [f]; norm_num
        have han : AnalyticAt ℂ (1 - f) 0 :=
          analyticAt_const.sub ((analyticAt_const (v := (1 : ℂ)) (x := (0 : ℂ))).div
            ((Complex.differentiable_exp.analyticAt 0).add analyticAt_const) h0_ne)
        have h0 : meromorphicOrderAt (1 - f) 0 = 0 := by
          rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
          simp
        exact hm2.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
          (mem_univ 0) (mem_univ z) (by simp [h0])
      have hmul := characteristic_mul_top_le hr hm1 ho1 hm2 ho2
      have hneg1 : characteristic (1 - f) ⊤ r = characteristic (fun x ↦ f x - 1) ⊤ r := by
        have h1 : (1 - f) = -(fun x ↦ f x - 1) := by ext z; simp
        rw [h1, characteristic_neg_top]
      have hs := abs_characteristic_sub_characteristic_shift_le (f := f) (a₀ := (1 : ℂ))
        hf_mero (r := r)
      have h2f : characteristic (f ^ 2) ⊤ r = 2 * characteristic f ⊤ r := by
        rw [characteristic_pow_top hf_mero]
        simp
      have hcr : characteristic f ⊤ r ≤ r / Real.pi + C := by
        rw [hf_eq]; exact hC r (by linarith)
      simp only [norm_one, Real.posLog_one] at hs
      change characteristic (f ^ 2 * (1 - f)) ⊤ r ≤
        characteristic (f ^ 2) ⊤ r + characteristic (1 - f) ⊤ r at hmul
      have hrpi : 0 ≤ r / Real.pi := div_nonneg (zero_le_one.trans hr) Real.pi_pos.le
      have hdiv : 4 * r / Real.pi = 4 * (r / Real.pi) := by ring
      linarith [(abs_le.mp hs).1, hrpi, hdiv]
  exact ⟨hf_nonconst, hP_sc, hQ_sc, hQ_deriv, heq, hshare, hratio, hineq⟩

/-- Disproof of the literal Example 1.6 (`\label{ex1.6}`, `main.tex:148`). -/
theorem ex1_6_disproof :
    let f : ℂ → ℂ := fun z ↦ Complex.exp z / (Complex.exp z + 1)
    let P : MvPolynomial (Fin 4) (ℂ → ℂ) := MvPolynomial.X 0 - MvPolynomial.X 1
    let Q : MvPolynomial (Fin 4) (ℂ → ℂ) :=
      MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C (fun _ ↦ (3 : ℂ)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    let z₀ : ℂ := Complex.log (-1 / 2)
    NonConstantMeromorphic f ∧
      IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧ ContainsDeriv Q ∧
      evalDiffPoly P f z₀ = 1 ∧
      evalDiffPoly Q f z₀ = 13 ∧
      evalDiffPoly Q f z₀ - 1 ≠ evalDiffPoly P f z₀ - 1 ∧
      ¬ ShareValueCM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q f) ∧
      ¬ ShareValueIM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q f) ∧
      ¬ ∃ c : ℂ,
        (fun z ↦ evalDiffPoly Q f z - 1) =ᶠ[codiscrete ℂ]
          fun z ↦ c * (evalDiffPoly P f z - 1) := by
  intro f P Q z₀
  have hf_nonconst : NonConstantMeromorphic f := nonConstantMeromorphic_exp_div_exp_add_one
  have hf_mero : Meromorphic f := hf_nonconst.meromorphic
  have hexp_z0 : Complex.exp z₀ = -1 / 2 := Complex.exp_log (by norm_num)
  have hden_z0 : Complex.exp z₀ + 1 ≠ 0 := by rw [hexp_z0]; norm_num
  have hf_an : ∀ w : ℂ, Complex.exp w + 1 ≠ 0 → AnalyticAt ℂ f w := fun w hw ↦
    (Complex.differentiable_exp.analyticAt w).div
      ((Complex.differentiable_exp.analyticAt w).add analyticAt_const) hw
  have hf_z0 : f z₀ = -1 := by dsimp [f]; rw [hexp_z0]; norm_num
  have hderiv1 : ∀ w : ℂ, Complex.exp w + 1 ≠ 0 → deriv f w = f w - f w ^ 2 := fun w hw ↦ by
    dsimp only [f]
    exact (hasDerivAt_exp_div_exp_add_one hw).deriv
  have hderiv2 : ∀ w : ℂ, Complex.exp w + 1 ≠ 0 →
      iteratedDeriv 2 f w = (1 - 2 * f w) * (f w - f w ^ 2) := fun w hw ↦
    (iteratedDeriv_two_exp_div_exp_add_one_eventuallyEq hw).eq_of_nhds
  have hderiv3 : ∀ w : ℂ, Complex.exp w + 1 ≠ 0 →
      iteratedDeriv 3 f w = (-2 * (f w - f w ^ 2)) * (f w - f w ^ 2) +
        (1 - 2 * f w) * ((1 - 2 * f w) * (f w - f w ^ 2)) := fun w hw ↦ by
    rw [iteratedDeriv_succ, (iteratedDeriv_two_exp_div_exp_add_one_eventuallyEq hw).deriv_eq]
    have hg : HasDerivAt f (f w - f w ^ 2) w := by
      dsimp only [f]
      exact hasDerivAt_exp_div_exp_add_one hw
    have hd : HasDerivAt (fun u ↦ (1 - 2 * f u) * (f u - f u ^ 2))
        ((-2 * (f w - f w ^ 2)) * (f w - f w ^ 2) +
          (1 - 2 * f w) * ((1 - 2 * f w) * (f w - f w ^ 2))) w := by
      exact ((hasDerivAt_const w (1 : ℂ)).fun_sub (hg.const_mul 2)).fun_mul
        (hg.fun_sub (hg.fun_pow 2)) |>.congr_deriv (by ring)
    exact hd.deriv
  have hf1_z0 : iteratedDeriv 1 f z₀ = -2 := by
    rw [iteratedDeriv_one, hderiv1 z₀ hden_z0, hf_z0]
    norm_num
  have hf2_z0 : iteratedDeriv 2 f z₀ = -6 := by
    rw [hderiv2 z₀ hden_z0, hf_z0]
    norm_num
  have hf3_z0 : iteratedDeriv 3 f z₀ = -26 := by
    rw [hderiv3 z₀ hden_z0, hf_z0]
    norm_num
  have hevalP : evalDiffPoly P f z₀ = 1 := by
    simp only [P, evalDiffPoly_sub, evalDiffPoly_X, Fin.val_zero, Fin.val_one, iteratedDeriv_zero,
      hf_z0, hf1_z0]
    norm_num
  have hevalQ : evalDiffPoly Q f z₀ = 13 := by
    simp only [Q, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
      evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, hf_z0, hf1_z0, hf2_z0, hf3_z0]
    norm_num
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have h := hevalP
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
    have h := hevalQ
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hP_map : P = MvPolynomial.map constPolyHom (MvPolynomial.X 0 - MvPolynomial.X 1) := by
    simp [P, MvPolynomial.map_X]
  have hQ_map : Q = MvPolynomial.map constPolyHom
      (MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
    simp [Q, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hP_sc := hP_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hP_map ▸ hP_ne0)
  have hQ_sc := hQ_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hQ_map ▸ hQ_ne0)
  have hQ_deriv : ContainsDeriv Q := by
    rw [containsDeriv_iff]
    refine ⟨Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1, ?_, 1, by simp, by simp⟩
    rw [MvPolynomial.mem_support_iff]
    let d₀ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    have hcoeff : (Q.coeff d₀) 0 = 1 := by
      have hm : Q =
          MvPolynomial.monomial (Finsupp.single 0 2) 1 +
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) (fun _ ↦ -3) +
            MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 2) 1 +
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1)
              (-1) +
            MvPolynomial.monomial d₀ 1 := by
        have hs02 : (2 : ℕ) • Finsupp.single (0 : Fin 4) 1 = Finsupp.single 0 2 := by
          ext i; simp [Finsupp.single_apply]
        have hs13 : (3 : ℕ) • Finsupp.single (1 : Fin 4) 1 = Finsupp.single 1 3 := by
          ext i; simp [Finsupp.single_apply]
        have hs03 : (3 : ℕ) • Finsupp.single (0 : Fin 4) 1 = Finsupp.single 0 3 := by
          ext i; simp [Finsupp.single_apply]
        have hs12 : (2 : ℕ) • Finsupp.single (1 : Fin 4) 1 = Finsupp.single 1 2 := by
          ext i; simp [Finsupp.single_apply]
        simp only [Q, d₀, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
          MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, map_neg, one_pow,
          mul_one, hs02, hs13, hs03, hs12]
        have h3 : (-(fun _ : ℂ ↦ (3 : ℂ))) = fun _ ↦ (-3 : ℂ) := by ext; simp
        rw [← map_neg, h3]
      rw [hm]
      have hd1 : Finsupp.single (0 : Fin 4) 2 ≠ d₀ := fun h ↦ by
        have := congr_fun (congr_arg DFunLike.coe h) 2; simp [d₀] at this
      have hd2 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 3 ≠ d₀ := fun h ↦ by
        have := congr_fun (congr_arg DFunLike.coe h) 2; simp [d₀] at this
      have hd3 : Finsupp.single (0 : Fin 4) 3 + Finsupp.single 1 2 ≠ d₀ := fun h ↦ by
        have := congr_fun (congr_arg DFunLike.coe h) 2; simp [d₀] at this
      have hd4 : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 + Finsupp.single 3 1 ≠ d₀ :=
        fun h ↦ by have := congr_fun (congr_arg DFunLike.coe h) 2; simp [d₀] at this
      change (((MvPolynomial.monomial (Finsupp.single (0 : Fin 4) 2) (1 : ℂ → ℂ) +
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) (fun _ ↦ (-3 : ℂ)) +
          MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 2) (1 : ℂ → ℂ) +
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1)
            (-1 : ℂ → ℂ) +
          MvPolynomial.monomial d₀ (1 : ℂ → ℂ)).coeff d₀) 0) = 1
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        hd1, hd2, hd3, hd4, ↓reduceIte]
      norm_num
    intro h0
    have h2 := congr_fun h0 0
    rw [hcoeff] at h2
    norm_num at h2
  have hP_an : AnalyticAt ℂ (fun z ↦ evalDiffPoly P f z - 1) z₀ := by
    have heqP : (fun z ↦ evalDiffPoly P f z - 1) =ᶠ[𝓝 z₀] fun z ↦ f z ^ 2 - 1 := by
      have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
        isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
      filter_upwards [hopen.mem_nhds hden_z0] with w hw
      simp only [P, evalDiffPoly_sub, evalDiffPoly_X, Fin.val_zero, Fin.val_one,
        iteratedDeriv_zero, iteratedDeriv_one, hderiv1 w hw]
      ring
    exact (((hf_an z₀ hden_z0).pow 2).sub analyticAt_const).congr heqP.symm
  have hQ_an : AnalyticAt ℂ (fun z ↦ evalDiffPoly Q f z - 1) z₀ := by
    let g1 : ℂ → ℂ := fun z ↦ f z - f z ^ 2
    let g2 : ℂ → ℂ := fun z ↦ (1 - 2 * f z) * g1 z
    let g3 : ℂ → ℂ := fun z ↦ (-2 * g1 z) * g1 z + (1 - 2 * f z) * g2 z
    have hfa := hf_an z₀ hden_z0
    have hg1 : AnalyticAt ℂ g1 z₀ := hfa.sub (hfa.pow 2)
    have hg2 : AnalyticAt ℂ g2 z₀ :=
      (analyticAt_const.sub (analyticAt_const.mul hfa)).mul hg1
    have hg3 : AnalyticAt ℂ g3 z₀ :=
      ((analyticAt_const.mul hg1).mul hg1).add
        ((analyticAt_const.sub (analyticAt_const.mul hfa)).mul hg2)
    have hpoly_an : AnalyticAt ℂ
        (fun z ↦ f z ^ 2 - 3 * f z * g1 z ^ 3 + f z ^ 3 * g1 z ^ 2 -
          f z * g1 z * g3 z + f z * g1 z * g2 z - 1) z₀ :=
      (((((hfa.pow 2).sub ((analyticAt_const.mul hfa).mul (hg1.pow 3))).add
        ((hfa.pow 3).mul (hg1.pow 2))).sub ((hfa.mul hg1).mul hg3)).add
        ((hfa.mul hg1).mul hg2)).sub analyticAt_const
    have heqQ : (fun z ↦ evalDiffPoly Q f z - 1) =ᶠ[𝓝 z₀]
        fun z ↦ f z ^ 2 - 3 * f z * g1 z ^ 3 + f z ^ 3 * g1 z ^ 2 -
          f z * g1 z * g3 z + f z * g1 z * g2 z - 1 := by
      have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
        isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
      filter_upwards [hopen.mem_nhds hden_z0] with w hw
      simp only [Q, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
        evalDiffPoly_C, evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, iteratedDeriv_zero, iteratedDeriv_one,
        hderiv1 w hw, hderiv2 w hw, hderiv3 w hw, g1, g2, g3]
    exact hpoly_an.congr heqQ.symm
  have hvalP : 0 < valMult (evalDiffPoly P f) (1 : ℂ) z₀ := by
    rw [valMult_coe, zeroMultiplicity_def, divisor_apply (by
      rw [show (fun z ↦ evalDiffPoly P f z - 1) = fun z ↦ f z - deriv f z - 1 by
        ext z; simp [P, evalDiffPoly_sub, evalDiffPoly_X, iteratedDeriv_one]]
      exact ((hf_mero.sub hf_mero.deriv).sub (Meromorphic.const 1)).meromorphicOn) (mem_univ z₀)]
    have hd : deriv (fun z ↦ evalDiffPoly P f z - 1) z₀ = 4 := by
      have heqP : (fun z ↦ evalDiffPoly P f z - 1) =ᶠ[𝓝 z₀] fun z ↦ f z ^ 2 - 1 := by
        have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
          isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
        filter_upwards [hopen.mem_nhds hden_z0] with w hw
        simp only [P, evalDiffPoly_sub, evalDiffPoly_X, Fin.val_zero, Fin.val_one,
          iteratedDeriv_zero, iteratedDeriv_one, hderiv1 w hw]
        ring
      rw [heqP.deriv_eq]
      have hhas : HasDerivAt (fun z ↦ f z ^ 2 - 1) (2 * f z₀ * (f z₀ - f z₀ ^ 2)) z₀ := by
        have hg : HasDerivAt f (f z₀ - f z₀ ^ 2) z₀ := by
          dsimp only [f]
          exact hasDerivAt_exp_div_exp_add_one hden_z0
        exact ((hg.fun_pow 2).fun_sub (hasDerivAt_const z₀ (1 : ℂ))).congr_deriv (by ring)
      rw [hhas.deriv, hf_z0]
      norm_num
    have hord1 : analyticOrderAt (fun z ↦ evalDiffPoly P f z - 1) z₀ = 1 :=
      hP_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by rw [hevalP, sub_self])
        (by rw [hd]; norm_num)
    rw [hP_an.meromorphicOrderAt_eq, hord1]
    simp
  have hvalQ : valMult (evalDiffPoly Q f) (1 : ℂ) z₀ = 0 := by
    have hmQ : Meromorphic (fun z ↦ evalDiffPoly Q f z - 1) := by
      have h1 := meromorphic_iteratedDeriv hf_mero 1
      have h2 := meromorphic_iteratedDeriv hf_mero 2
      have h3 := meromorphic_iteratedDeriv hf_mero 3
      have hfun : (fun z ↦ evalDiffPoly Q f z - 1) =
          fun z ↦ f z ^ 2 - 3 * f z * iteratedDeriv 1 f z ^ 3 +
            f z ^ 3 * iteratedDeriv 1 f z ^ 2 -
            f z * iteratedDeriv 1 f z * iteratedDeriv 3 f z +
            f z * iteratedDeriv 1 f z * iteratedDeriv 2 f z - 1 := by
        ext z
        simp [Q, evalDiffPoly_add, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow,
          evalDiffPoly_C, evalDiffPoly_X]
      rw [hfun]
      exact Meromorphic.sub (Meromorphic.add (Meromorphic.sub (Meromorphic.add
        (Meromorphic.sub (fun z ↦ (hf_mero z).pow 2) (((Meromorphic.const 3).mul hf_mero).mul
          (fun z ↦ (h1 z).pow 3)))
        (Meromorphic.mul (fun z ↦ (hf_mero z).pow 3) (fun z ↦ (h1 z).pow 2)))
        ((hf_mero.mul h1).mul h3)) ((hf_mero.mul h1).mul h2)) (Meromorphic.const 1)
    rw [valMult_coe, zeroMultiplicity_def, divisor_apply hmQ.meromorphicOn (mem_univ z₀),
      hQ_an.meromorphicOrderAt_eq, hQ_an.analyticOrderAt_eq_zero.mpr (by rw [hevalQ]; norm_num)]
    simp
  have hnotIM : ¬ ShareValueIM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q f) := by
    rw [shareValueIM_iff]
    intro h
    have := (h z₀).mp hvalP
    omega
  have hnotCM : ¬ ShareValueCM (1 : ℂ) (evalDiffPoly P f) (evalDiffPoly Q f) := by
    rw [shareValueCM_iff]
    intro h
    have := h z₀
    omega
  have hnoc : ¬ ∃ c : ℂ,
      (fun z ↦ evalDiffPoly Q f z - 1) =ᶠ[codiscrete ℂ]
        fun z ↦ c * (evalDiffPoly P f z - 1) := by
    rintro ⟨c, hc⟩
    have h1 := hQ_an.continuousAt.continuousWithinAt.tendsto (s := {z₀}ᶜ)
    have h2 : Tendsto (fun z ↦ c * (evalDiffPoly P f z - 1)) (𝓝[≠] z₀)
        (𝓝 (c * (evalDiffPoly P f z₀ - 1))) :=
      (continuousAt_const.mul hP_an.continuousAt).continuousWithinAt.tendsto
    have heq_z0 := tendsto_nhds_unique
      (h1.congr' (hc.filter_mono (nhdsNE_le_codiscrete z₀))) h2
    rw [hevalQ, hevalP] at heq_z0
    norm_num at heq_z0
  refine ⟨hf_nonconst, hP_sc, hQ_sc, hQ_deriv, hevalP, hevalQ, ?_, hnotCM, hnotIM, hnoc⟩
  rw [hevalQ, hevalP]
  norm_num

end Papers.arxiv_1608_02543
