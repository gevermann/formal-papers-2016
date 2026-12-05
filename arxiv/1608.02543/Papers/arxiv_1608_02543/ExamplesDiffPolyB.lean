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
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers
import Papers.arxiv_1608_02543.SpecialFuncHelpers

/-!
# Examples 1.7–1.8: Differential Polynomials with Logistic Functions (Part B)

Formalizes Examples 1.7 and 1.8 from Section 1 of Banerjee and Chakraborty,
*On the Generalizations Of Br\"{u}ck Conjecture* (`arXiv:1608.02543`), illustrating sharpness of
inequality `(1.9)` under condition `(ii)` and for non-constant small functions (`a(z) = 1 / z`).

## Main declarations

* `ex1_7`: `f = (exp z + 1)⁻¹`, `P[f] = (f')^2 - f f''`, `Q[f] = 2 f (f')^2 - f^2 f''` sharing
  `1` CM.
* `ex1_8`: `f = (exp z + 1)⁻¹`, `P[f] = (f')^2`, `Q[f] = f f'' - f^2 f'` sharing small function
  `a(z) = z⁻¹` CM.

## Source correspondence

* `main.tex`, Section 1 (lines 149–150).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-- Formalization of Example 1.7 (`\label{ex1.7}`, `main.tex:149`). -/
theorem ex1_7 :
    let f : ℂ → ℂ := fun z ↦ 1 / (Complex.exp z + 1)
    let P : MvPolynomial (Fin 3) (ℂ → ℂ) :=
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2
    let Q : MvPolynomial (Fin 3) (ℂ → ℂ) :=
      MvPolynomial.C (fun _ ↦ (2 : ℂ)) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2
    NonConstantMeromorphic f ∧
      IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ EachMonomialHasF Q ∧
      lowerDeg Q = 3 ∧ upperDeg P = 2 ∧ lowerDeg P = 2 ∧
      2 * upperDeg P - lowerDeg P < lowerDeg Q ∧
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
  have hP_val : ∀ z : ℂ, Complex.exp z + 1 ≠ 0 →
      evalDiffPoly P f z = f z ^ 3 - f z ^ 4 := fun z hz ↦ by
    simp only [P, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow, evalDiffPoly_X,
      Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one, hf_eq,
      (hasDerivAt_inv_exp_add_one hz).deriv, iteratedDeriv_two_inv_exp_add_one hz]
    ring
  have hQ_val : ∀ z : ℂ, Complex.exp z + 1 ≠ 0 →
      evalDiffPoly Q f z = f z ^ 3 - f z ^ 4 := fun z hz ↦ by
    simp only [Q, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow, evalDiffPoly_C,
      evalDiffPoly_X, Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero,
      iteratedDeriv_one, hf_eq, (hasDerivAt_inv_exp_add_one hz).deriv,
      iteratedDeriv_two_inv_exp_add_one hz]
    ring
  have heq : evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    rw [hP_val z hz, hQ_val z hz]
  have hevalP0 : evalDiffPoly P f 0 = 1 / 16 := by
    rw [hP_val 0 h0_ne]
    simp [f]
    norm_num
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have h := hevalP0
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
    have h : evalDiffPoly Q f 0 = 1 / 16 := by
      rw [hQ_val 0 h0_ne]; simp [f]; norm_num
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hP_map : P = MvPolynomial.map constPolyHom
      (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2) := by
    simp [P, MvPolynomial.map_X]
  have hQ_map : Q = MvPolynomial.map constPolyHom
      (MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2) := by
    simp [Q, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hP_sc := hP_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hP_map ▸ hP_ne0)
  have hQ_sc := hQ_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hQ_map ▸ hQ_ne0)
  let dp₁ : Fin 3 →₀ ℕ := Finsupp.single 1 2
  let dp₂ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hdp_ne : dp₁ ≠ dp₂ := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) 0
    simp [dp₁, dp₂] at this
  have hP_mon : P = MvPolynomial.monomial dp₁ 1 + MvPolynomial.monomial dp₂ (-1) := by
    have hsm : (2 : ℕ) • Finsupp.single (1 : Fin 3) 1 = Finsupp.single 1 2 := by
      ext i; simp [Finsupp.single_apply]
    simp only [P, dp₁, dp₂, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, map_neg, one_pow, mul_one, hsm]
  have hP_supp : P.support = {dp₁, dp₂} := by
    ext d
    rw [MvPolynomial.mem_support_iff, hP_mon]
    change (MvPolynomial.monomial dp₁ (1 : ℂ → ℂ) +
      MvPolynomial.monomial dp₂ (-1 : ℂ → ℂ)).coeff d ≠ 0 ↔ _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases h1 : d = dp₁
      · exact Or.inl h1
      · by_cases h2 : d = dp₂
        · exact Or.inr h2
        · exfalso
          apply hne
          simp [Ne.symm h1, Ne.symm h2]
    · rintro (rfl | rfl)
      · rw [ite_eq_left rfl, ite_eq_right hdp_ne.symm, add_zero]
        exact fun h ↦ one_ne_zero (congr_fun h 0)
      · rw [ite_eq_right hdp_ne, ite_eq_left rfl, zero_add]
        exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  have hdeg_dp1 : monomialDeg dp₁ = 2 := by simp [dp₁]
  have hdeg_dp2 : monomialDeg dp₂ = 2 := by simp [dp₂, monomialDeg_add]
  have hP_upper : upperDeg P = 2 := by
    rw [upperDeg_def, hP_supp, Finset.sup_insert, Finset.sup_singleton, hdeg_dp1, hdeg_dp2,
      max_self]
  have hP_lower : lowerDeg P = 2 := by
    have hne : P.support.Nonempty := by rw [hP_supp]; simp
    refine le_antisymm ?_ ?_
    · exact (lowerDeg_le_monomialDeg (by rw [hP_supp]; simp)).trans_eq hdeg_dp1
    · rw [lowerDeg_def, dite_eq_left hne]
      refine Finset.le_inf' _ _ fun d hd ↦ ?_
      rw [hP_supp, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [hdeg_dp1, hdeg_dp2]
  let dq₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  let dq₂ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
  have hdq_ne : dq₁ ≠ dq₂ := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) 2
    simp [dq₁, dq₂] at this
  have hQ_mon : Q = MvPolynomial.monomial dq₁ (fun _ ↦ 2) + MvPolynomial.monomial dq₂ (-1) := by
    have hsm : (2 : ℕ) • Finsupp.single (1 : Fin 3) 1 = Finsupp.single 1 2 := by
      ext i; simp [Finsupp.single_apply]
    have hsm0 : (2 : ℕ) • Finsupp.single (0 : Fin 3) 1 = Finsupp.single 0 2 := by
      ext i; simp [Finsupp.single_apply]
    simp only [Q, dq₁, dq₂, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, map_neg, one_pow, mul_one,
      hsm, hsm0]
  have hQ_supp : Q.support = {dq₁, dq₂} := by
    ext d
    rw [MvPolynomial.mem_support_iff, hQ_mon]
    change (MvPolynomial.monomial dq₁ (fun _ : ℂ ↦ (2 : ℂ)) +
      MvPolynomial.monomial dq₂ (-1 : ℂ → ℂ)).coeff d ≠ 0 ↔ _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases h1 : d = dq₁
      · exact Or.inl h1
      · by_cases h2 : d = dq₂
        · exact Or.inr h2
        · exfalso; apply hne; simp [Ne.symm h1, Ne.symm h2]
    · rintro (rfl | rfl)
      · rw [ite_eq_left rfl, ite_eq_right hdq_ne.symm, add_zero]
        exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
      · rw [ite_eq_right hdq_ne, ite_eq_left rfl, zero_add]
        exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  have hdeg_dq1 : monomialDeg dq₁ = 3 := by simp [dq₁, monomialDeg_add]
  have hdeg_dq2 : monomialDeg dq₂ = 3 := by simp [dq₂, monomialDeg_add]
  have hQ_lower : lowerDeg Q = 3 := by
    have hne : Q.support.Nonempty := by rw [hQ_supp]; simp
    refine le_antisymm ?_ ?_
    · exact (lowerDeg_le_monomialDeg (by rw [hQ_supp]; simp)).trans_eq hdeg_dq1
    · rw [lowerDeg_def, dite_eq_left hne]
      refine Finset.le_inf' _ _ fun d hd ↦ ?_
      rw [hQ_supp, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp [hdeg_dq1, hdeg_dq2]
  have hQ_deriv : ContainsDeriv Q := by
    rw [containsDeriv_iff]
    refine ⟨dq₁, ?_, 1, by simp, ?_⟩
    · rw [hQ_supp]; simp
    · simp [dq₁]
  have hQ_hasF : EachMonomialHasF Q := by
    rw [eachMonomialHasF_iff, hQ_supp]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · simp [dq₁]
    · rw [Finset.mem_singleton.mp hd']; simp [dq₂]
  have hP_mero : Meromorphic (evalDiffPoly P f) := by
    have hfun : evalDiffPoly P f = fun z ↦ iteratedDeriv 1 f z ^ 2 - f z * iteratedDeriv 2 f z := by
      ext z; simp [P, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow, evalDiffPoly_X]
    rw [hfun]
    exact Meromorphic.sub (fun z ↦ ((meromorphic_iteratedDeriv hf_mero 1) z).pow 2)
      (hf_mero.mul (meromorphic_iteratedDeriv hf_mero 2))
  have hPa_ne_top : meromorphicOrderAt (fun w ↦ evalDiffPoly P f w - 1) 0 ≠ ⊤ := by
    have heqP : (fun w ↦ evalDiffPoly P f w - 1) =ᶠ[𝓝 0] fun w ↦ f w ^ 3 - f w ^ 4 - 1 := by
      have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
        isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
      filter_upwards [hopen.mem_nhds h0_ne] with w hw
      rw [hP_val w hw]
    have hfa := (analyticAt_const (v := (1 : ℂ)) (x := (0 : ℂ))).div
      ((Complex.differentiable_exp.analyticAt 0).add analyticAt_const) h0_ne
    have han : AnalyticAt ℂ (fun w ↦ evalDiffPoly P f w - 1) 0 :=
      (((hfa.pow 3).sub (hfa.pow 4)).sub analyticAt_const).congr heqP.symm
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
      refine ⟨4 * C + Real.log 2, fun r hr ↦ ?_⟩
      have hQ_cod : evalDiffPoly Q f =ᶠ[codiscrete ℂ] f ^ 3 * (1 - f) := by
        filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
        rw [hQ_val z hz]
        simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply]
        ring
      rw [characteristic_congr_codiscrete hQ_cod (by linarith)]
      have hm1 : Meromorphic (f ^ 3) := fun z ↦ (hf_mero z).pow 3
      have hm2 : Meromorphic (1 - f) := (Meromorphic.const 1).sub hf_mero
      have ho1 : ∀ z, meromorphicOrderAt (f ^ 3) z ≠ ⊤ := fun z ↦ by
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
      have h3f : characteristic (f ^ 3) ⊤ r = 3 * characteristic f ⊤ r := by
        rw [characteristic_pow_top hf_mero]
        simp
      have hcr : characteristic f ⊤ r ≤ r / Real.pi + C := by
        rw [hf_eq]; exact hC r (by linarith)
      simp only [norm_one, Real.posLog_one] at hs
      change characteristic (f ^ 3 * (1 - f)) ⊤ r ≤
        characteristic (f ^ 3) ⊤ r + characteristic (1 - f) ⊤ r at hmul
      have hdiv : 4 * r / Real.pi = 4 * (r / Real.pi) := by ring
      linarith [(abs_le.mp hs).1, hdiv]
  exact ⟨hf_nonconst, hP_sc, hQ_sc, hQ_deriv, hQ_hasF, hQ_lower, hP_upper, hP_lower,
    by omega, heq, hshare, hratio, hineq⟩

/-- Formalization of Example 1.8 (`\label{ex1.8}`, `main.tex:150`). -/
theorem ex1_8 :
    let f : ℂ → ℂ := fun z ↦ 1 / (Complex.exp z + 1)
    let P : MvPolynomial (Fin 3) (ℂ → ℂ) := MvPolynomial.X 1 ^ 2
    let Q : MvPolynomial (Fin 3) (ℂ → ℂ) :=
      MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1
    let a : ℂ → ℂ := fun z ↦ z⁻¹
    NonConstantMeromorphic f ∧
      Meromorphic a ∧ ¬ (a =ᶠ[codiscrete ℂ] 0) ∧
      IsSmallFunction f a ∧
      IsSmallCoeffDiffPoly f P ∧ IsSmallCoeffDiffPoly f Q ∧
      ContainsDeriv Q ∧ EachMonomialHasF Q ∧
      evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f ∧
      evalDiffPoly Q f =ᶠ[codiscrete ℂ]
        (fun z ↦ Complex.exp (2 * z) / (Complex.exp z + 1) ^ 4) ∧
      ShareSmallFunCM a (evalDiffPoly P f) (evalDiffPoly Q f) ∧
      (fun z ↦ (evalDiffPoly Q f z - a z) / (evalDiffPoly P f z - a z)) =ᶠ[codiscrete ℂ]
        (fun _ ↦ 1) ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
        ∀ S : ℝ → ℝ, IsSmallErrorMeas (evalDiffPoly Q f) S →
          ¬ ∀ r ∈ I,
            4 * truncatedLogCounting f ⊤ r +
              truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
              2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
              truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / a z)) 0 r +
              reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / a z))
                (fun z ↦ evalDiffPoly P f z / a z) 0 0 r <
              lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
  intro f P Q a
  have hf_eq : f = fun z ↦ (Complex.exp z + 1)⁻¹ := funext fun z ↦ one_div _
  have hf_nonconst : NonConstantMeromorphic f := by
    simpa only [← hf_eq] using nonConstantMeromorphic_inv_exp_add_one
  have hf_mero : Meromorphic f := hf_nonconst.meromorphic
  have ha_mero : Meromorphic a := Meromorphic.id.inv
  have h0_ne : Complex.exp 0 + 1 ≠ 0 := by norm_num
  have ha_ord0 : meromorphicOrderAt a 0 = -1 := by
    change meromorphicOrderAt (id : ℂ → ℂ)⁻¹ 0 = -1
    rw [meromorphicOrderAt_inv, meromorphicOrderAt_id]
  have ha_nz : ¬ (a =ᶠ[codiscrete ℂ] 0) :=
    not_eventuallyEq_codiscrete_zero_of_ne_top (z := 0) (by rw [ha_ord0]; decide)
  have ha_small : IsSmallFunction f a := by
    rw [isSmallFunction_def]
    refine ⟨ha_mero, ?_⟩
    have hchar_a : ∀ r : ℝ, 1 ≤ r → characteristic a ⊤ r = Real.log r := fun r hr ↦ by
      have hprox : proximity a ⊤ r = 0 := by
        rw [proximity_top]
        refine circleAverage_const_on_circle fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hr)] at hz
        rw [show a z = z⁻¹ from rfl, norm_inv, hz, Real.posLog_eq_zero_iff,
          abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr))]
        exact inv_le_one_of_one_le₀ hr
      have hcnt : ValueDistribution.logCounting a ⊤ r = Real.log r := by
        rw [show a = (id : ℂ → ℂ)⁻¹ from rfl, ValueDistribution.logCounting_inv,
          ValueDistribution.logCounting_zero]
        have hdiv : divisor (id : ℂ → ℂ) univ =
            Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) := by
          ext z
          have hid : (id : ℂ → ℂ) = (· - (0 : ℂ)) := funext fun w ↦ (sub_zero w).symm
          rw [hid]
          by_cases hz : z = 0
          · subst hz
            simpa using divisor_sub_const_self (𝕜 := ℂ) (z₀ := (0 : ℂ)) (U := univ) (mem_univ 0)
          · simpa [hz] using divisor_sub_const_of_ne (𝕜 := ℂ) (U := univ) (z₀ := (0 : ℂ)) hz
        have hpos : (divisor (id : ℂ → ℂ) univ)⁺ =
            Function.locallyFinsuppWithin.single (0 : ℂ) 1 := by
          rw [hdiv, posPart_eq_self.mpr]
          intro z
          by_cases hz : z = 0 <;> simp [hz]
        rw [hpos, Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const
          (by simp [zero_le_one.trans hr])]
        simp
      change proximity a ⊤ r + ValueDistribution.logCounting a ⊤ r = Real.log r
      rw [hprox, hcnt, zero_add]
    have hf_lb : ∀ r : ℝ, 1 ≤ r →
        r / Real.pi - Real.log r - 1 / Real.pi ≤ characteristic f ⊤ r := fun r hr ↦ by
      have hm : 0 ≤ proximity f ⊤ r := (proximity_nonneg : (0 : ℝ → ℝ) ≤ proximity f ⊤) r
      have hcnt := logCounting_inv_exp_add_one_ge hr
      rw [← hf_eq] at hcnt
      change r / Real.pi - Real.log r - 1 / Real.pi ≤
        proximity f ⊤ r + ValueDistribution.logCounting f ⊤ r
      linarith
    rw [isSmallErrorMeas_def]
    refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
    have hlog : ∀ᶠ r : ℝ in atTop,
        Real.log r ≤ ε * (r / Real.pi - Real.log r - 1 / Real.pi) := by
      have hlim := ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (2 * Real.pi * (1 + ε))))
      have hlin : Tendsto (fun r : ℝ ↦ (ε / (2 * Real.pi)) * r) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_id
      filter_upwards [hlim, hlin.eventually_ge_atTop (ε / Real.pi),
        eventually_ge_atTop (1 : ℝ)] with r hr hlin_r hr1
      simp only [rpow_one] at hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have h1 := (div_lt_iff₀ hr_pos).mp hr
      have h2 : (1 + ε) * Real.log r < (ε / (2 * Real.pi)) * r := by
        calc (1 + ε) * Real.log r
            < (1 + ε) * ((ε / (2 * Real.pi * (1 + ε))) * r) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = (ε / (2 * Real.pi)) * r := by field_simp [Real.pi_ne_zero]
      have he1 : ε * (r / Real.pi) = 2 * ((ε / (2 * Real.pi)) * r) := by ring
      have h3 : (1 + ε) * Real.log r + ε / Real.pi < ε * (r / Real.pi) := by linarith
      have h4 : ε * (r / Real.pi - Real.log r - 1 / Real.pi) =
          ε * (r / Real.pi) - ε * Real.log r - ε / Real.pi := by ring
      linarith
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlog] with r hr1 hr_log _
    rw [hchar_a r hr1, abs_of_nonneg (Real.log_nonneg hr1)]
    exact hr_log.trans (mul_le_mul_of_nonneg_left (hf_lb r hr1) hε.le)
  have hP_val : ∀ z : ℂ, Complex.exp z + 1 ≠ 0 →
      evalDiffPoly P f z = (f z ^ 2 - f z) ^ 2 := fun z hz ↦ by
    simp only [P, evalDiffPoly_pow, evalDiffPoly_X, Fin.val_one, iteratedDeriv_one, hf_eq,
      (hasDerivAt_inv_exp_add_one hz).deriv]
  have hQ_val : ∀ z : ℂ, Complex.exp z + 1 ≠ 0 →
      evalDiffPoly Q f z = (f z ^ 2 - f z) ^ 2 := fun z hz ↦ by
    simp only [Q, evalDiffPoly_sub, evalDiffPoly_mul, evalDiffPoly_pow, evalDiffPoly_X,
      Fin.val_zero, Fin.val_one, Fin.val_two, iteratedDeriv_zero, iteratedDeriv_one, hf_eq,
      (hasDerivAt_inv_exp_add_one hz).deriv, iteratedDeriv_two_inv_exp_add_one hz]
    ring
  have heq : evalDiffPoly P f =ᶠ[codiscrete ℂ] evalDiffPoly Q f := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    rw [hP_val z hz, hQ_val z hz]
  have hQ_formula : evalDiffPoly Q f =ᶠ[codiscrete ℂ]
      fun z ↦ Complex.exp (2 * z) / (Complex.exp z + 1) ^ 4 := by
    filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
    rw [hQ_val z hz]
    dsimp only [f]
    rw [show 2 * z = z + z by ring, Complex.exp_add]
    field_simp [hz]
    ring
  have hevalP0 : evalDiffPoly P f 0 = 1 / 16 := by
    rw [hP_val 0 h0_ne]; simp [f]; norm_num
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have h := hevalP0
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
    have h : evalDiffPoly Q f 0 = 1 / 16 := by
      rw [hQ_val 0 h0_ne]; simp [f]; norm_num
    rw [h0, evalDiffPoly_zero] at h
    norm_num at h
  have hP_map : P = MvPolynomial.map constPolyHom (MvPolynomial.X 1 ^ 2) := by
    simp [P, MvPolynomial.map_X]
  have hQ_map : Q = MvPolynomial.map constPolyHom
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by
    simp [Q, MvPolynomial.map_X]
  have hP_sc := hP_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hP_map ▸ hP_ne0)
  have hQ_sc := hQ_map ▸ isSmallCoeffDiffPoly_of_map_const hf_nonconst (hQ_map ▸ hQ_ne0)
  let dq₁ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let dq₂ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  have hdq_ne : dq₁ ≠ dq₂ := fun h ↦ by
    have := congr_fun (congr_arg DFunLike.coe h) 2
    simp [dq₁, dq₂] at this
  have hQ_mon : Q = MvPolynomial.monomial dq₁ 1 + MvPolynomial.monomial dq₂ (-1) := by
    have hsm0 : (2 : ℕ) • Finsupp.single (0 : Fin 3) 1 = Finsupp.single 0 2 := by
      ext i; simp [Finsupp.single_apply]
    simp only [Q, dq₁, dq₂, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, map_neg, one_pow, mul_one, hsm0]
  have hQ_supp : Q.support = {dq₁, dq₂} := by
    ext d
    rw [MvPolynomial.mem_support_iff, hQ_mon]
    change (MvPolynomial.monomial dq₁ (1 : ℂ → ℂ) +
      MvPolynomial.monomial dq₂ (-1 : ℂ → ℂ)).coeff d ≠ 0 ↔ _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases h1 : d = dq₁
      · exact Or.inl h1
      · by_cases h2 : d = dq₂
        · exact Or.inr h2
        · exfalso; apply hne; simp [Ne.symm h1, Ne.symm h2]
    · rintro (rfl | rfl)
      · simp only [hdq_ne.symm, ↓reduceIte, add_zero]
        exact fun h ↦ one_ne_zero (congr_fun h 0)
      · simp only [hdq_ne, ↓reduceIte, zero_add]
        exact fun h ↦ by have h0 := congr_fun h 0; norm_num at h0
  have hQ_deriv : ContainsDeriv Q := by
    rw [containsDeriv_iff]
    refine ⟨dq₁, ?_, 2, by simp, ?_⟩
    · rw [hQ_supp]; simp
    · simp [dq₁]
  have hQ_hasF : EachMonomialHasF Q := by
    rw [eachMonomialHasF_iff, hQ_supp]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · simp [dq₁]
    · rw [Finset.mem_singleton.mp hd']; simp [dq₂]
  have hP_mero : Meromorphic (evalDiffPoly P f) := by
    rw [show evalDiffPoly P f = fun z ↦ iteratedDeriv 1 f z ^ 2 by
      ext z; simp [P, evalDiffPoly_pow, evalDiffPoly_X]]
    exact fun z ↦ ((meromorphic_iteratedDeriv hf_mero 1) z).pow 2
  have hPa_ne_top : meromorphicOrderAt (fun w ↦ evalDiffPoly P f w - a w) 0 ≠ ⊤ := by
    have heqP : evalDiffPoly P f =ᶠ[𝓝 0] fun w ↦ (f w ^ 2 - f w) ^ 2 := by
      have hopen : IsOpen {w : ℂ | Complex.exp w + 1 ≠ 0} :=
        isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)
      filter_upwards [hopen.mem_nhds h0_ne] with w hw
      rw [hP_val w hw]
    have hfa := (analyticAt_const (v := (1 : ℂ)) (x := (0 : ℂ))).div
      ((Complex.differentiable_exp.analyticAt 0).add analyticAt_const) h0_ne
    have hPan : AnalyticAt ℂ (evalDiffPoly P f) 0 :=
      (((hfa.pow 2).sub hfa).pow 2).congr heqP.symm
    have hneg : meromorphicOrderAt (-a) 0 = -1 := by
      rw [← meromorphicOrderAt_neg, ha_ord0]
    have hPord : 0 ≤ meromorphicOrderAt (evalDiffPoly P f) 0 := hPan.meromorphicOrderAt_nonneg
    change meromorphicOrderAt (evalDiffPoly P f + -a) 0 ≠ ⊤
    rw [meromorphicOrderAt_add_of_ne (hP_mero 0) (ha_mero 0).neg
      (by rw [hneg]; exact (lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hPord).ne'),
      hneg, min_eq_right (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hPord)]
    decide
  have hshare : ShareSmallFunCM a (evalDiffPoly P f) (evalDiffPoly Q f) :=
    shareSmallFunCM_of_eventuallyEq heq
  have hratio := codiscrete_div_eq_one_of_eq hP_mero ha_mero hPa_ne_top heq
  have hineq : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ I : Set ℝ, HasInfiniteLinearMeasure I →
      ∀ S : ℝ → ℝ, IsSmallErrorMeas (evalDiffPoly Q f) S →
        ¬ ∀ r ∈ I,
          4 * truncatedLogCounting f ⊤ r +
            truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
            2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
            truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / a z)) 0 r +
            reducedCountingNeVal (deriv (fun z ↦ evalDiffPoly P f z / a z))
              (fun z ↦ evalDiffPoly P f z / a z) 0 0 r <
            lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
    refine not_ineq_1_9_of_bounds (fun r hr ↦ ?_) ?_
    · rw [hf_eq, truncatedLogCounting_inv_exp_add_one_eq]
      exact logCounting_inv_exp_add_one_ge hr
    · obtain ⟨C, hC⟩ := characteristic_inv_exp_add_one_le
      refine ⟨4 * C + 2 * Real.log 2, fun r hr ↦ ?_⟩
      have hQ_cod : evalDiffPoly Q f =ᶠ[codiscrete ℂ] (f * (f - 1)) ^ 2 := by
        filter_upwards [codiscrete_exp_add_one_ne_zero] with z hz
        rw [hQ_val z hz]
        simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
        ring
      have hm_prod : Meromorphic (f * (f - 1)) := hf_mero.mul (hf_mero.sub (Meromorphic.const 1))
      rw [characteristic_congr_codiscrete hQ_cod (by linarith),
        characteristic_pow_top hm_prod]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
      have ho1 : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z ↦ by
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
      have ho2 : ∀ z, meromorphicOrderAt (f - 1) z ≠ ⊤ := fun z ↦ by
        have hne : f 0 - 1 ≠ 0 := by simp [f]; norm_num
        have han : AnalyticAt ℂ (f - 1) 0 :=
          ((analyticAt_const (v := (1 : ℂ)) (x := (0 : ℂ))).div
            ((Complex.differentiable_exp.analyticAt 0).add analyticAt_const)
            h0_ne).sub analyticAt_const
        have h0 : meromorphicOrderAt (f - 1) 0 = 0 := by
          rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]
          simp
        have hm_sub : Meromorphic (f - 1) := hf_mero.sub (Meromorphic.const 1)
        exact hm_sub.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (mem_univ 0) (mem_univ z) (by simp [h0])
      have hmul := characteristic_mul_top_le hr hf_mero ho1 (hf_mero.sub (Meromorphic.const 1)) ho2
      have hs := abs_characteristic_sub_characteristic_shift_le (f := f) (a₀ := (1 : ℂ))
        hf_mero (r := r)
      have hcr : characteristic f ⊤ r ≤ r / Real.pi + C := by
        rw [hf_eq]; exact hC r (by linarith)
      simp only [norm_one, Real.posLog_one] at hs
      change characteristic (f * (f - 1)) ⊤ r ≤
        characteristic f ⊤ r + characteristic (f - 1) ⊤ r at hmul
      have hsub_eq : characteristic (f - 1) ⊤ r = characteristic (fun x ↦ f x - 1) ⊤ r := rfl
      have hdiv : 4 * r / Real.pi = 4 * (r / Real.pi) := by ring
      linarith [(abs_le.mp hs).1, hsub_eq, hdiv]
  exact ⟨hf_nonconst, ha_mero, ha_nz, ha_small, hP_sc, hQ_sc, hQ_deriv, hQ_hasF, heq,
    hQ_formula, hshare, hratio, hineq⟩

end Papers.arxiv_1608_02543
