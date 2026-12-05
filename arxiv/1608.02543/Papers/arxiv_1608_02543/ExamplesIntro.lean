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

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.Yamanoi
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers
import Papers.arxiv_1608_02543.SpecialFuncHelpers

/-!
# Examples 1.1–1.3: Value Sharing and Small Functions

Formalizes Examples 1.1, 1.2, and 1.3 from Section 1 of Banerjee and Chakraborty,
*On the Generalizations Of Br\"{u}ck Conjecture* (`arXiv:1608.02543`).

## Main declarations

* `ex1_1`: `f = 1 + exp (exp z)` and small function `a = (1 - exp (-z))⁻¹` sharing `a` CM with
  `f'`, with `N(r, 0; f') = 0` and `f - a = exp (-z) * (f' - a)`.
* `ex1_2`: `f = 1 + tan z` sharing `1` IM with `f'`, with `N(r, 0; f') = 0`.
* `ex1_3`: `f = 2 / (1 - exp (-2z))` sharing `1` IM with `f'`, with `N(r, 0; f') = 0`.

## Source correspondence

* `main.tex`, Section 1 (lines 80–91).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-- Formalization of Example 1.1 (`\label{ex1.1}`, `main.tex:80-81`). -/
theorem ex1_1 :
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.exp (Complex.exp z)
    let a : ℂ → ℂ := fun z ↦ (1 - Complex.exp (-z))⁻¹
    NonConstantMeromorphic f ∧
      Meromorphic a ∧ ¬ (a =ᶠ[codiscrete ℂ] 0) ∧
      IsSmallFunction f a ∧
      (fun z ↦ f z - a z) =ᶠ[codiscrete ℂ] (fun z ↦ Complex.exp (-z) * (deriv f z - a z)) ∧
      ShareSmallFunCM a f (deriv f) ∧
      (∀ r : ℝ, ValueDistribution.logCounting (deriv f) 0 r = 0) ∧
      ¬ ∃ c : ℂ, c ≠ 0 ∧
        (fun z ↦ f z - a z) =ᶠ[codiscrete ℂ] fun z ↦ c * (deriv f z - a z) := by
  intro f a
  have hf_diff : Differentiable ℂ f :=
    (differentiable_const 1).add (Complex.differentiable_exp.comp Complex.differentiable_exp)
  have hf_mero : Meromorphic f := fun z ↦ (hf_diff.analyticAt z).meromorphicAt
  have hcexp_neg_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z)) :=
    Complex.differentiable_exp.comp differentiable_neg
  have hden_diff : Differentiable ℂ (fun z : ℂ ↦ 1 - Complex.exp (-z)) :=
    (differentiable_const 1).sub hcexp_neg_diff
  have hden_mero : Meromorphic (fun z : ℂ ↦ 1 - Complex.exp (-z)) :=
    fun z ↦ (hden_diff.analyticAt z).meromorphicAt
  have ha_mero : Meromorphic a := hden_mero.inv
  have h1_ne : 1 - Complex.exp (-1) ≠ 0 := by
    intro h0
    have heq : Complex.exp (-1) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖Complex.exp (-1)‖ = Real.exp (-1) := by rw [Complex.norm_exp]; simp
    rw [heq, norm_one] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have ha_codis : ∀ᶠ z : ℂ in codiscrete ℂ, 1 - Complex.exp (-z) ≠ 0 := by
    refine codiscrete_ne_zero_of_ne_top hden_mero (z := 1) ?_
    have han : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp (-z)) 1 := hden_diff.analyticAt 1
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr h1_ne]
    simp
  have hf_nonconst : NonConstantMeromorphic f := by
    refine nonConstantMeromorphic_of_values hf_mero (hf_diff.analyticAt 0)
      (hf_diff.analyticAt (Real.pi * Complex.I)) ?_
    dsimp [f]
    rw [Complex.exp_zero, Complex.exp_pi_mul_I]
    intro heq
    have hre := congr_arg Complex.re (add_left_cancel heq)
    simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.ofReal_re] at hre
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  have hden_ord : meromorphicOrderAt (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 = 1 := by
    have han : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 := hden_diff.analyticAt 0
    have h0 : 1 - Complex.exp (-0) = 0 := by simp
    have hd : deriv (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 = 1 := by
      have hhas : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-z)) (Complex.exp (-0)) 0 := by
        have hcomp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (Complex.exp (-0) * -1) 0 :=
          (Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)
        exact (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hcomp |>.congr_deriv (by ring)
      rw [hhas.deriv, neg_zero, Complex.exp_zero]
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (by simp [hd])]
    simp
  have ha_ord0 : meromorphicOrderAt a 0 = -1 := by
    change meromorphicOrderAt (fun z : ℂ ↦ 1 - Complex.exp (-z))⁻¹ 0 = -1
    rw [meromorphicOrderAt_inv, hden_ord]
  have ha_nz : ¬ (a =ᶠ[codiscrete ℂ] 0) :=
    not_eventuallyEq_codiscrete_zero_of_ne_top (z := 0) (by rw [ha_ord0]; decide)
  have ha_small : IsSmallFunction f a := by
    rw [isSmallFunction_def]
    refine ⟨ha_mero, ?_⟩
    let h : ℂ → ℂ := fun z ↦ 1 - Complex.exp (-z)
    have hcexp_neg_mero : Meromorphic (fun z : ℂ ↦ Complex.exp (-z)) :=
      fun z ↦ (hcexp_neg_diff.analyticAt z).meromorphicAt
    have hm_neg : Meromorphic (fun z : ℂ ↦ -Complex.exp (-z)) := hcexp_neg_mero.neg
    set C0 := max |Real.log ‖Complex.exp 0‖|
        |Real.log ‖meromorphicTrailingCoeffAt Complex.exp 0‖| +
      Real.log 2 + max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
    have ha_bd : ∀ r : ℝ, 0 ≤ r → characteristic a ⊤ r ≤ r / Real.pi + C0 := fun r hr ↦ by
      have h1 : |characteristic Complex.exp ⊤ r - characteristic Complex.exp⁻¹ ⊤ r| ≤
          max |Real.log ‖Complex.exp 0‖| |Real.log ‖meromorphicTrailingCoeffAt Complex.exp 0‖| :=
        characteristic_sub_characteristic_inv_le meromorphic_cexp
      have h2 : characteristic (fun z : ℂ ↦ -Complex.exp (-z)) ⊤ r =
          characteristic Complex.exp⁻¹ ⊤ r := by
        rw [show (fun z : ℂ ↦ -Complex.exp (-z)) = -Complex.exp⁻¹ from by
          ext z; simp [Complex.exp_neg], characteristic_neg_top]
      have h3 : |characteristic (fun z : ℂ ↦ -Complex.exp (-z)) ⊤ r - characteristic h ⊤ r| ≤
          Real.log 2 := by
        have hs := abs_characteristic_sub_characteristic_shift_le
          (f := fun z : ℂ ↦ -Complex.exp (-z)) (a₀ := (-1 : ℂ)) hm_neg (r := r)
        have hh : (fun x : ℂ ↦ (-Complex.exp (-x)) - (-1 : ℂ)) = h := by
          ext x; dsimp [h]; ring
        rwa [hh, norm_neg, norm_one, Real.posLog_one, zero_add] at hs
      have h4 : |characteristic h ⊤ r - characteristic h⁻¹ ⊤ r| ≤
          max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖| :=
        characteristic_sub_characteristic_inv_le hden_mero
      have h_a : h⁻¹ = a := rfl
      rw [h_a] at h4
      linarith [(abs_le.mp h1).1, (abs_le.mp h3).1, (abs_le.mp h4).1,
        characteristic_cexp_top hr]
    have hf_lb : ∀ r : ℝ, 1 ≤ r →
        (1 / 3 : ℝ) * Real.exp (r / 2) - Real.log 2 ≤ characteristic f ⊤ r := fun r hr ↦ by
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      let g : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp z)
      have hg_diff : Differentiable ℂ g :=
        Complex.differentiable_exp.comp Complex.differentiable_exp
      set w : ℂ := ((r / 2 : ℝ) : ℂ)
      have hw_norm : ‖w‖ = r / 2 := by
        dsimp [w]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbd := posLog_norm_le_characteristic_of_differentiable hg_diff w (R := r)
        (by rw [hw_norm]; linarith)
      have hrat : (r + ‖w‖) / (r - ‖w‖) = 3 := by rw [hw_norm]; field_simp [hr_pos.ne']; ring
      have hgw : ‖g w‖ = Real.exp (Real.exp (r / 2)) := by
        dsimp [g, w]
        rw [Complex.norm_exp, ← Complex.ofReal_exp, Complex.ofReal_re]
      have hpos : Real.posLog ‖g w‖ = Real.exp (r / 2) := by
        rw [hgw, Real.posLog_eq_log (by
          rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (Real.exp_pos _).le),
          Real.log_exp]
      rw [hrat, hpos] at hbd
      have hs := abs_characteristic_sub_characteristic_shift_le (f := f) (a₀ := (1 : ℂ))
        hf_mero (r := r)
      have hgf : (fun z ↦ f z - 1) = g := by ext z; simp [f, g]
      rw [hgf, norm_one, Real.posLog_one] at hs
      linarith [(abs_le.mp hs).1]
    rw [isSmallErrorMeas_def]
    refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
    set R : ℝ := max 1 (24 * (1 / Real.pi + (C0 + ε * Real.log 2) + 1) / ε)
    filter_upwards [eventually_ge_atTop R] with r hr _
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr2 : 24 * (1 / Real.pi + (C0 + ε * Real.log 2) + 1) / ε ≤ r :=
      (le_max_right _ _).trans hr
    have hmul : 24 * (1 / Real.pi + (C0 + ε * Real.log 2) + 1) ≤ ε * r :=
      (div_le_iff₀' hε).mp hr2
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hC0_nn : 0 ≤ C0 := add_nonneg (add_nonneg (le_max_of_le_left (abs_nonneg _))
      (Real.log_nonneg (by norm_num))) (le_max_of_le_left (abs_nonneg _))
    have hCr : C0 + ε * Real.log 2 ≤ (C0 + ε * Real.log 2) * r :=
      le_mul_of_one_le_right (add_nonneg hC0_nn (mul_nonneg hε.le (Real.log_nonneg (by norm_num))))
        hr1
    have h1 : (1 / Real.pi + (C0 + ε * Real.log 2)) * r ≤ (ε / 24) * r ^ 2 := by
      have h2 : 24 * (1 / Real.pi + (C0 + ε * Real.log 2)) ≤ ε * r := by linarith
      have h3 : (1 / Real.pi + (C0 + ε * Real.log 2)) * 24 * r ≤ ε * r * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      linarith [show (ε / 24) * r ^ 2 = (ε * r * r) / 24 by ring]
    have hrpi : r / Real.pi = (1 / Real.pi) * r := by ring
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r / 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
    have hexp_ge : r ^ 2 / 8 ≤ Real.exp (r / 2) := by linarith
    have ha_nn : 0 ≤ characteristic a ⊤ r := characteristic_nonneg hr1
    rw [abs_of_nonneg ha_nn]
    calc characteristic a ⊤ r ≤ r / Real.pi + C0 := ha_bd r (by linarith)
      _ ≤ ε * ((1 / 3 : ℝ) * (r ^ 2 / 8) - Real.log 2) := by linarith
      _ ≤ ε * ((1 / 3 : ℝ) * Real.exp (r / 2) - Real.log 2) := by nlinarith
      _ ≤ ε * characteristic f ⊤ r := mul_le_mul_of_nonneg_left (hf_lb r hr1) hε.le
  have hderiv_eq : ∀ z : ℂ, deriv f z = Complex.exp z * Complex.exp (Complex.exp z) := fun z ↦ by
    have hcomp := (Complex.hasDerivAt_exp (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)
    have hadd := (hasDerivAt_const z (1 : ℂ)).fun_add hcomp
    have hdrv : deriv f z = 0 + Complex.exp (Complex.exp z) * Complex.exp z := hadd.deriv
    rw [hdrv]
    ring
  have hdf_diff : Differentiable ℂ (deriv f) := by
    rw [funext hderiv_eq]
    exact Complex.differentiable_exp.mul
      (Complex.differentiable_exp.comp Complex.differentiable_exp)
  have hdf_mero : Meromorphic (deriv f) := fun z ↦ (hdf_diff.analyticAt z).meromorphicAt
  have hrel : (fun z ↦ f z - a z) =ᶠ[codiscrete ℂ]
      fun z ↦ Complex.exp (-z) * (deriv f z - a z) := by
    filter_upwards [ha_codis] with z hz
    rw [hderiv_eq z]
    dsimp only [f, a]
    have hcexp : Complex.exp (-z) * Complex.exp z = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    calc 1 + Complex.exp (Complex.exp z) - (1 - Complex.exp (-z))⁻¹
        = Complex.exp (Complex.exp z) - Complex.exp (-z) * (1 - Complex.exp (-z))⁻¹ := by
          field_simp [hz]; ring
      _ = Complex.exp (-z) * (Complex.exp z * Complex.exp (Complex.exp z) -
            (1 - Complex.exp (-z))⁻¹) := by
          rw [mul_sub, ← mul_assoc, hcexp, one_mul]
  have hshare : ShareSmallFunCM a f (deriv f) := by
    rw [shareSmallFunCM_def, shareValueCM_iff]
    intro z
    simp only [valMult_zero, zeroMultiplicity_def]
    by_cases hz : 1 - Complex.exp (-z) = 0
    · have hf_ord : 0 ≤ meromorphicOrderAt f z := (hf_diff.analyticAt z).meromorphicOrderAt_nonneg
      have hdf_ord : 0 ≤ meromorphicOrderAt (deriv f) z :=
        (hdf_diff.analyticAt z).meromorphicOrderAt_nonneg
      have hden_z : meromorphicOrderAt (fun w : ℂ ↦ 1 - Complex.exp (-w)) z = 1 := by
        have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (-w)) z := hden_diff.analyticAt z
        have hd : deriv (fun w : ℂ ↦ 1 - Complex.exp (-w)) z = 1 := by
          have hhas : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (-w)) (Complex.exp (-z)) z := by
            have hcomp := (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
            exact (hasDerivAt_const z (1 : ℂ)).fun_sub hcomp |>.congr_deriv (by ring)
          rw [hhas.deriv]
          linear_combination -hz
        rw [han.meromorphicOrderAt_eq,
          han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (by simp [hd])]
        simp
      have ha_ord : meromorphicOrderAt a z = -1 := by
        change meromorphicOrderAt (fun w : ℂ ↦ 1 - Complex.exp (-w))⁻¹ z = -1
        rw [meromorphicOrderAt_inv, hden_z]
      have hord1 : meromorphicOrderAt (fun w ↦ f w - a w) z = -1 := by
        have hneg : meromorphicOrderAt (-a) z = -1 := by rw [← meromorphicOrderAt_neg, ha_ord]
        change meromorphicOrderAt (f + -a) z = -1
        rw [meromorphicOrderAt_add_of_ne (hf_mero z) (ha_mero z).neg
          (by rw [hneg]; exact (lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hf_ord).ne'),
          hneg, min_eq_right (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hf_ord)]
      have hord2 : meromorphicOrderAt (fun w ↦ deriv f w - a w) z = -1 := by
        have hneg : meromorphicOrderAt (-a) z = -1 := by rw [← meromorphicOrderAt_neg, ha_ord]
        change meromorphicOrderAt (deriv f + -a) z = -1
        rw [meromorphicOrderAt_add_of_ne (hdf_mero z) (ha_mero z).neg
          (by rw [hneg]; exact (lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hdf_ord).ne'),
          hneg, min_eq_right (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hdf_ord)]
      change ((divisor (f - a) univ) z).toNat = ((divisor (deriv f - a) univ) z).toNat
      rw [divisor_apply (hf_mero.sub ha_mero).meromorphicOn (mem_univ z),
        divisor_apply (hdf_mero.sub ha_mero).meromorphicOn (mem_univ z)]
      change (meromorphicOrderAt (fun w ↦ f w - a w) z).untop₀.toNat =
        (meromorphicOrderAt (fun w ↦ deriv f w - a w) z).untop₀.toNat
      rw [hord1, hord2]
    · have hmul : (fun w ↦ f w - a w) =ᶠ[𝓝 z]
          fun w ↦ Complex.exp (-w) * (deriv f w - a w) := by
        have hopen : IsOpen {w : ℂ | 1 - Complex.exp (-w) ≠ 0} :=
          isOpen_ne.preimage (continuous_const.sub (Complex.continuous_exp.comp continuous_neg))
        filter_upwards [hopen.mem_nhds hz] with w hw
        rw [hderiv_eq w]
        dsimp only [f, a]
        have hcexp : Complex.exp (-w) * Complex.exp w = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        calc 1 + Complex.exp (Complex.exp w) - (1 - Complex.exp (-w))⁻¹
            = Complex.exp (Complex.exp w) - Complex.exp (-w) * (1 - Complex.exp (-w))⁻¹ := by
              field_simp [hw]; ring
          _ = Complex.exp (-w) * (Complex.exp w * Complex.exp (Complex.exp w) -
                (1 - Complex.exp (-w))⁻¹) := by
              rw [mul_sub, ← mul_assoc, hcexp, one_mul]
      have he_ord : meromorphicOrderAt (fun w : ℂ ↦ Complex.exp (-w)) z = 0 := by
        have han := hcexp_neg_diff.analyticAt z
        rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero (-z))]
        simp
      have hord : meromorphicOrderAt (fun w ↦ f w - a w) z =
          meromorphicOrderAt (fun w ↦ deriv f w - a w) z := by
        rw [meromorphicOrderAt_congr (nhdsWithin_le_nhds hmul)]
        change meromorphicOrderAt ((fun w ↦ Complex.exp (-w)) * (deriv f - a)) z =
          meromorphicOrderAt (deriv f - a) z
        rw [meromorphicOrderAt_mul ((hcexp_neg_diff.analyticAt z).meromorphicAt)
            ((hdf_mero.sub ha_mero) z),
          he_ord, zero_add]
      change ((divisor (f - a) univ) z).toNat = ((divisor (deriv f - a) univ) z).toNat
      rw [divisor_apply (hf_mero.sub ha_mero).meromorphicOn (mem_univ z),
        divisor_apply (hdf_mero.sub ha_mero).meromorphicOn (mem_univ z)]
      change (meromorphicOrderAt (fun w ↦ f w - a w) z).untop₀.toNat =
        (meromorphicOrderAt (fun w ↦ deriv f w - a w) z).untop₀.toNat
      rw [hord]
  have hlogcnt : ∀ r : ℝ, ValueDistribution.logCounting (deriv f) 0 r = 0 := fun r ↦ by
    refine logCounting_zero_eq_zero_of_divisor_le (fun z ↦ ?_) r
    have hne : deriv f z ≠ 0 := by
      rw [hderiv_eq z]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have han : AnalyticOnNhd ℂ (deriv f) univ := hdf_diff.differentiableOn.analyticOnNhd isOpen_univ
    rw [han.divisor_apply (mem_univ z), (han z (mem_univ z)).analyticOrderAt_eq_zero.mpr hne]
    simp
  have hnoc : ¬ ∃ c : ℂ, c ≠ 0 ∧
      (fun z ↦ f z - a z) =ᶠ[codiscrete ℂ] fun z ↦ c * (deriv f z - a z) := by
    rintro ⟨c, _, hc⟩
    have hprod : (fun z ↦ (Complex.exp (-z) - c) * (deriv f z - a z)) =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hrel, hc] with z hz1 hz2
      simp only [Pi.zero_apply]
      linear_combination -hz1 + hz2
    have hdf_ord0 : meromorphicOrderAt (deriv f - a) 0 = -1 := by
      have hdf_ord : 0 ≤ meromorphicOrderAt (deriv f) 0 :=
        (hdf_diff.analyticAt 0).meromorphicOrderAt_nonneg
      have hneg : meromorphicOrderAt (-a) 0 = -1 := by rw [← meromorphicOrderAt_neg, ha_ord0]
      change meromorphicOrderAt (deriv f + -a) 0 = -1
      rw [meromorphicOrderAt_add_of_ne (hdf_mero 0) (ha_mero 0).neg
        (by rw [hneg]; exact (lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hdf_ord).ne'),
        hneg, min_eq_right (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hdf_ord)]
    have hcexp_ne_top : meromorphicOrderAt (fun z : ℂ ↦ Complex.exp (-z) - c) 0 ≠ ⊤ := by
      have han : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (-z) - c) 0 :=
        (hcexp_neg_diff.analyticAt 0).sub analyticAt_const
      intro htop
      rw [han.meromorphicOrderAt_eq] at htop
      have htop_an : analyticOrderAt (fun z : ℂ ↦ Complex.exp (-z) - c) 0 = ⊤ := by
        cases h : analyticOrderAt (fun z : ℂ ↦ Complex.exp (-z) - c) 0 <;> simp_all
      have hev0 : (fun z : ℂ ↦ Complex.exp (-z) - c) =ᶠ[𝓝 0] 0 :=
        analyticOrderAt_eq_top.mp htop_an
      have hderiv0 : deriv (fun z : ℂ ↦ Complex.exp (-z) - c) 0 = 0 := by
        rw [hev0.deriv_eq]; simp
      have hderiv1 : deriv (fun z : ℂ ↦ Complex.exp (-z) - c) 0 = -1 := by
        have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z) - c) (-Complex.exp (-0)) 0 := by
          have hcomp := (Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)
          exact hcomp.fun_sub (hasDerivAt_const (0 : ℂ) c) |>.congr_deriv (by ring)
        rw [hd.deriv]
        simp
      have h01 := hderiv0.symm.trans hderiv1
      norm_num at h01
    have hm_sub : MeromorphicAt (fun z : ℂ ↦ Complex.exp (-z) - c) 0 :=
      (hcexp_neg_diff.analyticAt 0).sub analyticAt_const |>.meromorphicAt
    have hprod_ne : meromorphicOrderAt
        (fun z ↦ (Complex.exp (-z) - c) * (deriv f z - a z)) 0 ≠ ⊤ := by
      change meromorphicOrderAt ((fun z ↦ Complex.exp (-z) - c) * (deriv f - a)) 0 ≠ ⊤
      rw [meromorphicOrderAt_mul hm_sub ((hdf_mero.sub ha_mero) 0), hdf_ord0]
      cases h : meromorphicOrderAt (fun z : ℂ ↦ Complex.exp (-z) - c) 0 with
      | top => exact absurd h hcexp_ne_top
      | coe n => simp
    exact not_eventuallyEq_codiscrete_zero_of_ne_top hprod_ne hprod
  exact ⟨hf_nonconst, ha_mero, ha_nz, ha_small, hrel, hshare, hlogcnt, hnoc⟩

/-- Formalization of Example 1.2 (`\label{ex1.2}`, `main.tex:86-88`). -/
theorem ex1_2 :
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.tan z
    NonConstantMeromorphic f ∧
      (∀ z : ℂ, f z - 1 = Complex.tan z) ∧
      (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] (fun z ↦ Complex.tan z ^ 2) ∧
      ShareValueIM (1 : ℂ) f (deriv f) ∧
      (∀ r : ℝ, ValueDistribution.logCounting (deriv f) 0 r = 0) ∧
      ¬ ∃ c : ℂ, (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ c * (f z - 1) := by
  intro f
  have hsin_mero : Meromorphic Complex.sin := meromorphic_of_analyticOnNhd analyticOnNhd_csin
  have hcos_mero : Meromorphic Complex.cos := meromorphic_of_analyticOnNhd analyticOnNhd_ccos
  have htan_eq : Complex.tan = fun z ↦ Complex.sin z / Complex.cos z :=
    funext Complex.tan_eq_sin_div_cos
  have htan_mero : Meromorphic Complex.tan := by
    rw [htan_eq]
    exact hsin_mero.div hcos_mero
  have hf_mero : Meromorphic f := (Meromorphic.const 1).add htan_mero
  have hcos_codis : ∀ᶠ z : ℂ in codiscrete ℂ, Complex.cos z ≠ 0 := by
    refine codiscrete_ne_zero_of_ne_top hcos_mero (z := 0) ?_
    have ha := Complex.differentiable_cos.analyticAt 0
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr (by simp [Complex.cos_zero])]
    simp
  have htan_an0 : AnalyticAt ℂ Complex.tan 0 := by
    rw [htan_eq]
    exact (Complex.differentiable_sin.analyticAt 0).div (Complex.differentiable_cos.analyticAt 0)
      (by simp)
  have htan_an_pi4 : AnalyticAt ℂ Complex.tan (↑(Real.pi / 4) : ℂ) := by
    rw [htan_eq]
    refine (Complex.differentiable_sin.analyticAt _).div
      (Complex.differentiable_cos.analyticAt _) ?_
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
    exact_mod_cast (by positivity : (0 : ℝ) < √2 / 2).ne'
  have hf_nonconst : NonConstantMeromorphic f := by
    refine nonConstantMeromorphic_of_values hf_mero (analyticAt_const.add htan_an0)
      (analyticAt_const.add htan_an_pi4) ?_
    dsimp [f]
    rw [Complex.tan_zero, ← Complex.ofReal_tan, Real.tan_pi_div_four]
    norm_num
  have hf_sub : ∀ z : ℂ, f z - 1 = Complex.tan z := fun z ↦ by dsimp [f]; ring
  have hderiv_codis : deriv f =ᶠ[codiscrete ℂ] fun z ↦ (Complex.cos z)⁻¹ ^ 2 := by
    filter_upwards [hcos_codis] with z hz
    have hd : HasDerivAt f (1 / Complex.cos z ^ 2) z := by
      dsimp only [f]
      exact (hasDerivAt_const z (1 : ℂ)).fun_add (Complex.hasDerivAt_tan hz) |>.congr_deriv
        (by ring)
    rw [hd.deriv, one_div, inv_pow]
  have hdf_sub : (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ Complex.tan z ^ 2 := by
    filter_upwards [hcos_codis, hderiv_codis] with z hcos hder
    rw [hder, Complex.tan_eq_sin_div_cos]
    have hsc : Complex.sin z ^ 2 + Complex.cos z ^ 2 = 1 := Complex.sin_sq_add_cos_sq z
    field_simp [hcos]
    linear_combination -hsc
  have hshare : ShareValueIM (1 : ℂ) f (deriv f) :=
    shareValueIM_const_mul_sq one_ne_zero htan_mero (Eventually.of_forall hf_sub)
      (hdf_sub.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, one_mul])
  have hlogcnt : ∀ r : ℝ, ValueDistribution.logCounting (deriv f) 0 r = 0 := fun r ↦ by
    refine logCounting_zero_eq_zero_of_divisor_le (fun z ↦ ?_) r
    have hm_invsq : Meromorphic (fun w ↦ (Complex.cos w)⁻¹ ^ 2) := fun w ↦
      ((hcos_mero w).inv).pow 2
    rw [divisor_congr_codiscreteWithin hderiv_codis isOpen_univ,
      divisor_apply hm_invsq.meromorphicOn (mem_univ z)]
    have hord : meromorphicOrderAt (fun w ↦ (Complex.cos w)⁻¹ ^ 2) z =
        (2 : WithTop ℤ) * -meromorphicOrderAt Complex.cos z := by
      have hpow : (fun w ↦ (Complex.cos w)⁻¹ ^ 2) = (Complex.cos)⁻¹ ^ 2 := rfl
      rw [hpow, meromorphicOrderAt_pow (hcos_mero z).inv, meromorphicOrderAt_inv]
      rfl
    have hcos_ord : meromorphicOrderAt Complex.cos z =
        if Complex.cos z = 0 then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ) := by
      rw [(Complex.differentiable_cos.analyticAt z).meromorphicOrderAt_eq, analyticOrderAt_ccos]
      split_ifs <;> simp
    rw [hord, hcos_ord]
    by_cases hcz : Complex.cos z = 0
    · simp only [hcz, ↓reduceIte]
      have h2 : (2 : WithTop ℤ) * -((1 : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by decide
      rw [h2, WithTop.untop₀_coe, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
      omega
    · simp [hcz]
  have hnoc : ¬ ∃ c : ℂ, (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ c * (f z - 1) := by
    rintro ⟨c, hc⟩
    have hprod : (fun z ↦ Complex.tan z * (Complex.tan z - c)) =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hdf_sub, hc] with z hz1 hz2
      simp only [Pi.zero_apply, hf_sub z] at hz1 hz2 ⊢
      linear_combination -hz1 + hz2
    have htan_ord0 : meromorphicOrderAt Complex.tan 0 = 1 := by
      have hd : deriv Complex.tan 0 = 1 := by
        have hnz : Complex.cos 0 ≠ 0 := by rw [Complex.cos_zero]; exact one_ne_zero
        rw [(Complex.hasDerivAt_tan hnz).deriv, Complex.cos_zero, one_pow, div_one]
      rw [htan_an0.meromorphicOrderAt_eq,
        htan_an0.analyticOrderAt_eq_one_of_zero_deriv_ne_zero Complex.tan_zero (by simp [hd])]
      simp
    have hsub_ne_top : meromorphicOrderAt (fun z ↦ Complex.tan z - c) 0 ≠ ⊤ := by
      have han : AnalyticAt ℂ (fun z ↦ Complex.tan z - c) 0 := htan_an0.sub analyticAt_const
      intro htop
      rw [han.meromorphicOrderAt_eq] at htop
      have htop_an : analyticOrderAt (fun z ↦ Complex.tan z - c) 0 = ⊤ := by
        cases h : analyticOrderAt (fun z ↦ Complex.tan z - c) 0 <;> simp_all
      have hev0 : (fun z ↦ Complex.tan z - c) =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp htop_an
      have hd0 : deriv (fun z ↦ Complex.tan z - c) 0 = 0 := by rw [hev0.deriv_eq]; simp
      have hd1 : deriv (fun z ↦ Complex.tan z - c) 0 = 1 := by
        have hnz : Complex.cos 0 ≠ 0 := by rw [Complex.cos_zero]; exact one_ne_zero
        have hhas := (Complex.hasDerivAt_tan hnz).fun_sub (hasDerivAt_const (0 : ℂ) c)
        rw [hhas.deriv, Complex.cos_zero]
        norm_num
      exact one_ne_zero (hd1.symm.trans hd0)
    have hprod_ne : meromorphicOrderAt (fun z ↦ Complex.tan z * (Complex.tan z - c)) 0 ≠ ⊤ := by
      change meromorphicOrderAt (Complex.tan * (Complex.tan - fun _ ↦ c)) 0 ≠ ⊤
      rw [meromorphicOrderAt_mul (htan_mero 0)
        ((htan_mero 0).sub (analyticAt_const (v := c) (x := (0 : ℂ))).meromorphicAt), htan_ord0]
      cases h : meromorphicOrderAt (fun z ↦ Complex.tan z - c) 0 with
      | top => exact absurd h hsub_ne_top
      | coe n => simp
    exact not_eventuallyEq_codiscrete_zero_of_ne_top hprod_ne hprod
  exact ⟨hf_nonconst, hf_sub, hdf_sub, hshare, hlogcnt, hnoc⟩

/-- Formalization of Example 1.3 (`\label{ex1.3}`, `main.tex:89-91`). -/
theorem ex1_3 :
    let f : ℂ → ℂ := fun z ↦ 2 / (1 - Complex.exp (-2 * z))
    NonConstantMeromorphic f ∧
      deriv f =ᶠ[codiscrete ℂ]
        (fun z ↦ -4 * Complex.exp (-2 * z) / (1 - Complex.exp (-2 * z)) ^ 2) ∧
      (fun z ↦ f z - 1) =ᶠ[codiscrete ℂ]
        (fun z ↦ (1 + Complex.exp (-2 * z)) / (1 - Complex.exp (-2 * z))) ∧
      (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ]
        (fun z ↦ -((1 + Complex.exp (-2 * z)) / (1 - Complex.exp (-2 * z))) ^ 2) ∧
      ShareValueIM (1 : ℂ) f (deriv f) ∧
      (∀ r : ℝ, ValueDistribution.logCounting (deriv f) 0 r = 0) ∧
      ¬ ∃ c : ℂ, (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ c * (f z - 1) := by
  intro f
  have hm2_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-2 * z)) :=
    Complex.differentiable_exp.comp ((differentiable_const (-2 : ℂ)).mul differentiable_id)
  have hden_diff : Differentiable ℂ (fun z : ℂ ↦ 1 - Complex.exp (-2 * z)) :=
    (differentiable_const 1).sub hm2_diff
  have hnum_diff : Differentiable ℂ (fun z : ℂ ↦ 1 + Complex.exp (-2 * z)) :=
    (differentiable_const 1).add hm2_diff
  have hm2_mero : Meromorphic (fun z : ℂ ↦ Complex.exp (-2 * z)) :=
    fun z ↦ (hm2_diff.analyticAt z).meromorphicAt
  have hden_mero : Meromorphic (fun z : ℂ ↦ 1 - Complex.exp (-2 * z)) :=
    fun z ↦ (hden_diff.analyticAt z).meromorphicAt
  have hf_mero : Meromorphic f := (Meromorphic.const 2).div hden_mero
  have h1_ne : 1 - Complex.exp (-2 * (1 : ℂ)) ≠ 0 := by
    intro h0
    have heq := congr_arg Complex.re (sub_eq_zero.mp h0).symm
    have hre : Complex.exp (-2 * (1 : ℂ)) = ↑(Real.exp (-2)) := by
      rw [show (-2 * (1 : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    rw [hre, Complex.ofReal_re, Complex.one_re] at heq
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hden_codis : ∀ᶠ z : ℂ in codiscrete ℂ, 1 - Complex.exp (-2 * z) ≠ 0 := by
    refine codiscrete_ne_zero_of_ne_top hden_mero (z := 1) ?_
    have han : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp (-2 * z)) 1 := hden_diff.analyticAt 1
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr h1_ne]
    simp
  have hpi2_ne : 1 - Complex.exp (-2 * (↑Real.pi * Complex.I / 2)) ≠ 0 := by
    have he : -2 * (↑Real.pi * Complex.I / 2) = -(↑Real.pi * Complex.I) := by ring
    rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hf_nonconst : NonConstantMeromorphic f := by
    refine nonConstantMeromorphic_of_values hf_mero
      (analyticAt_const.div (hden_diff.analyticAt _) hpi2_ne)
      (analyticAt_const.div (hden_diff.analyticAt 1) h1_ne) ?_
    dsimp [f]
    have he : -2 * (↑Real.pi * Complex.I / 2) = -(↑Real.pi * Complex.I) := by ring
    rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
    intro heq
    have hval : 2 / (1 - (-1 : ℂ)⁻¹) = 1 := by norm_num
    rw [hval] at heq
    have h2 : (2 : ℂ) = 1 - Complex.exp (-2 * 1) := (div_eq_one_iff_eq h1_ne).mp heq.symm
    have hre := congr_arg Complex.re h2
    have hexp : Complex.exp (-2 * (1 : ℂ)) = ↑(Real.exp (-2)) := by
      rw [show (-2 * (1 : ℂ)) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    rw [hexp] at hre
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.re_ofNat] at hre
    linarith [Real.exp_pos (-2)]
  have hderiv_codis : deriv f =ᶠ[codiscrete ℂ]
      fun z ↦ -4 * Complex.exp (-2 * z) / (1 - Complex.exp (-2 * z)) ^ 2 := by
    filter_upwards [hden_codis] with z hz
    have hden_d : HasDerivAt (fun w : ℂ ↦ 1 - Complex.exp (-2 * w))
        (2 * Complex.exp (-2 * z)) z := by
      have hm : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) z := by
        simpa using (hasDerivAt_id z).const_mul (-2 : ℂ)
      have hc : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w)) (Complex.exp (-2 * z) * -2) z :=
        (Complex.hasDerivAt_exp (-2 * z)).comp z hm
      exact (hasDerivAt_const z (1 : ℂ)).fun_sub hc |>.congr_deriv (by ring)
    have hd := (hasDerivAt_const z (2 : ℂ)).fun_div hden_d hz
    change deriv f z = -4 * Complex.exp (-2 * z) / (1 - Complex.exp (-2 * z)) ^ 2
    rw [hd.deriv]
    set e := Complex.exp (-2 * z)
    field_simp [hz]
    ring
  let g : ℂ → ℂ := fun z ↦ (1 + Complex.exp (-2 * z)) / (1 - Complex.exp (-2 * z))
  have hg_mero : Meromorphic g :=
    Meromorphic.div (fun z ↦ (hnum_diff.analyticAt z).meromorphicAt) hden_mero
  have hf_sub : (fun z ↦ f z - 1) =ᶠ[codiscrete ℂ] g := by
    filter_upwards [hden_codis] with z hz
    dsimp only [f, g]
    set e := Complex.exp (-2 * z)
    field_simp [hz]
    ring
  have hdf_sub : (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ -1 * g z ^ 2 := by
    filter_upwards [hden_codis, hderiv_codis] with z hz hder
    rw [hder]
    dsimp only [g]
    set e := Complex.exp (-2 * z)
    field_simp [hz]
    ring
  have hdf_sub' : (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ -g z ^ 2 :=
    hdf_sub.mono fun z hz ↦ by simpa using hz
  have hshare : ShareValueIM (1 : ℂ) f (deriv f) :=
    shareValueIM_const_mul_sq (by norm_num : (-1 : ℂ) ≠ 0) hg_mero hf_sub hdf_sub
  have hlogcnt : ∀ r : ℝ, ValueDistribution.logCounting (deriv f) 0 r = 0 := fun r ↦ by
    refine logCounting_zero_eq_zero_of_divisor_le (fun z ↦ ?_) r
    have hm_num : Meromorphic (fun w : ℂ ↦ -4 * Complex.exp (-2 * w)) :=
      (Meromorphic.const (-4 : ℂ)).mul hm2_mero
    have hm_den : Meromorphic (fun w : ℂ ↦ (1 - Complex.exp (-2 * w)) ^ 2) := fun w ↦
      (hden_mero w).pow 2
    rw [divisor_congr_codiscreteWithin hderiv_codis isOpen_univ]
    change (divisor ((fun w ↦ -4 * Complex.exp (-2 * w)) /
      fun w ↦ (1 - Complex.exp (-2 * w)) ^ 2) univ) z ≤ 0
    rw [divisor_apply (hm_num.div hm_den).meromorphicOn (mem_univ z)]
    have hnum_ord : meromorphicOrderAt (fun w : ℂ ↦ -4 * Complex.exp (-2 * w)) z = 0 := by
      have han : AnalyticAt ℂ (fun w : ℂ ↦ -4 * Complex.exp (-2 * w)) z :=
        analyticAt_const.mul (hm2_diff.analyticAt z)
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (mul_ne_zero
        (by norm_num) (Complex.exp_ne_zero _))]
      simp
    have hden_ord : 0 ≤ meromorphicOrderAt (fun w ↦ (1 - Complex.exp (-2 * w)) ^ 2) z :=
      ((hden_diff.pow 2).analyticAt z).meromorphicOrderAt_nonneg
    have hdiv_ord : meromorphicOrderAt
        ((fun w ↦ -4 * Complex.exp (-2 * w)) / fun w ↦ (1 - Complex.exp (-2 * w)) ^ 2) z =
        -meromorphicOrderAt (fun w ↦ (1 - Complex.exp (-2 * w)) ^ 2) z := by
      rw [meromorphicOrderAt_div (hm_num z) (hm_den z), hnum_ord, zero_sub]
    rw [hdiv_ord]
    cases h : meromorphicOrderAt (fun w ↦ (1 - Complex.exp (-2 * w)) ^ 2) z with
    | top => simp
    | coe n =>
      have hn : 0 ≤ n := by rw [h] at hden_ord; exact_mod_cast hden_ord
      have hneg : -(n : WithTop ℤ) = ((-n : ℤ) : WithTop ℤ) := rfl
      rw [hneg, WithTop.untop₀_coe]
      omega
  have hnoc : ¬ ∃ c : ℂ, (fun z ↦ deriv f z - 1) =ᶠ[codiscrete ℂ] fun z ↦ c * (f z - 1) := by
    rintro ⟨c, hc⟩
    have hprod : (fun z ↦ g z * (g z + c)) =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hf_sub, hdf_sub', hc] with z hz1 hz2 hz3
      simp only [Pi.zero_apply]
      rw [hz2] at hz3
      calc g z * (g z + c) = -(-g z ^ 2) + c * g z := by ring
        _ = -(c * (f z - 1)) + c * (f z - 1) := by rw [hz3, hz1]
        _ = 0 := by ring
    have hden0 : meromorphicOrderAt (fun w : ℂ ↦ 1 - Complex.exp (-2 * w)) 0 = 1 := by
      have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 - Complex.exp (-2 * w)) 0 := hden_diff.analyticAt 0
      have hd : deriv (fun w : ℂ ↦ 1 - Complex.exp (-2 * w)) 0 = 2 := by
        have hm : HasDerivAt (fun w : ℂ ↦ -2 * w) (-2) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-2 : ℂ)
        have hcomp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * w)) (Complex.exp (-2 * 0) * -2) 0 :=
          (Complex.hasDerivAt_exp (-2 * (0 : ℂ))).comp 0 hm
        have hsub := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hcomp
        rw [hsub.deriv]
        norm_num
      rw [han.meromorphicOrderAt_eq,
        han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by rw [hd]; norm_num)]
      simp
    have hnum0 : meromorphicOrderAt (fun w : ℂ ↦ 1 + Complex.exp (-2 * w)) 0 = 0 := by
      have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 + Complex.exp (-2 * w)) 0 := hnum_diff.analyticAt 0
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by norm_num)]
      simp
    have hg0 : meromorphicOrderAt g 0 = -1 := by
      change meromorphicOrderAt ((fun w ↦ 1 + Complex.exp (-2 * w)) /
        fun w ↦ 1 - Complex.exp (-2 * w)) 0 = -1
      rw [meromorphicOrderAt_div ((hnum_diff.analyticAt 0).meromorphicAt) (hden_mero 0),
        hnum0, hden0]
      rfl
    have hgc0 : meromorphicOrderAt (g + fun _ ↦ c) 0 = -1 := by
      have hc0 : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ c) 0 :=
        analyticAt_const.meromorphicOrderAt_nonneg
      rw [meromorphicOrderAt_add_of_ne (hg_mero 0) analyticAt_const.meromorphicAt
        (by rw [hg0]; exact (lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hc0).ne),
        hg0, min_eq_left (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hc0)]
    have hprod_ne : meromorphicOrderAt (fun z ↦ g z * (g z + c)) 0 ≠ ⊤ := by
      change meromorphicOrderAt (g * (g + fun _ ↦ c)) 0 ≠ ⊤
      rw [meromorphicOrderAt_mul (hg_mero 0)
        ((hg_mero 0).add (analyticAt_const (v := c) (x := (0 : ℂ))).meromorphicAt), hg0, hgc0]
      decide
    exact not_eventuallyEq_codiscrete_zero_of_ne_top hprod_ne hprod
  exact ⟨hf_nonconst, hderiv_codis, hf_sub, hdf_sub', hshare, hlogcnt, hnoc⟩

end Papers.arxiv_1608_02543
