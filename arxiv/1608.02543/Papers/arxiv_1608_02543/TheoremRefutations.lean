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
import PaperLib.Analysis.Nevanlinna.Counting
import PaperLib.Analysis.Nevanlinna.Yamanoi
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Papers.arxiv_1608_02543.ExampleHelpers

/-!
# Refutations of Theorem 1.1 and Remark 1.1

Non-vacuity of the standing and local hypotheses of Theorem 1.1 and formal disproofs under
standard Lean axioms of Theorem 1.1 (both in general and under condition (i)) and Remark 1.1.

## Main declarations

* `standing_hypotheses_nonvacuous`: exhibits `f(z) = 1 + exp (exp z)`, `a = 1`, `P = X 0`,
  `Q = (-exp (-z) / (1 - exp z)) f' + (1 / (1 - exp z)) f`, `m = ⊤`, `λ = 1 / 2`,
  `I = Set.Ici 4`, and `S = 0`, satisfying all standing and local hypotheses of Theorem 1.1,
  condition (i), `1 ≤ lowerDeg Q`, and `NonConstantMeromorphic` for `P[f]`, `Q[f]`, `P[f] / a`,
  and `Q[f] / a`.
* `refutes_theorem_1_1`: disproves the literal quantified statement of Theorem 1.1.
* `refutes_theorem_1_1_with_condition_i`: disproves Theorem 1.1 even under condition (i).
* `refutes_remark_1_1`: disproves Remark 1.1 (`m = ⊤` together with condition (i) implies (a)).

## Source correspondence

* `main.tex`, Section 1 (lines 138–143).
-/

public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution

namespace Papers.arxiv_1608_02543

/-! ### Witness Construction `f(z) = 1 + exp (exp z)` -/

private noncomputable def wF (z : ℂ) : ℂ := 1 + Complex.exp (Complex.exp z)

private def wA (_ : ℂ) : ℂ := 1

private noncomputable def wC0 (z : ℂ) : ℂ := (1 - Complex.exp z)⁻¹

private noncomputable def wC1 (z : ℂ) : ℂ := -Complex.exp (-z) / (1 - Complex.exp z)

private noncomputable def wP : MvPolynomial (Fin 2) (ℂ → ℂ) := MvPolynomial.X 0

private noncomputable def wQ : MvPolynomial (Fin 2) (ℂ → ℂ) :=
  MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) wC1 +
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) wC0

private lemma differentiable_wF : Differentiable ℂ wF :=
  (differentiable_const (1 : ℂ)).add (Complex.differentiable_exp.comp Complex.differentiable_exp)

private lemma analyticOnNhd_wF : AnalyticOnNhd ℂ wF univ :=
  differentiable_wF.differentiableOn.analyticOnNhd isOpen_univ

private lemma meromorphic_wF : Meromorphic wF :=
  meromorphic_of_analyticOnNhd analyticOnNhd_wF

private lemma deriv_wF (z : ℂ) :
    deriv wF z = Complex.exp z * Complex.exp (Complex.exp z) := by
  have hd : HasDerivAt wF (Complex.exp (Complex.exp z) * Complex.exp z) z := by
    have hcomp := (Complex.hasDerivAt_exp (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)
    exact (hasDerivAt_const z (1 : ℂ)).fun_add hcomp |>.congr_deriv (by ring)
  rw [hd.deriv, mul_comm]

private lemma wF_zero_ne_pi_mul_I : wF 0 ≠ wF (Real.pi * Complex.I) := by
  intro heq
  have hre := congrArg Complex.re heq
  have h1 : (wF 0).re = 1 + Real.exp 1 := by
    simp [wF, Complex.exp_re]
  have h2 : (wF (Real.pi * Complex.I)).re = 1 + Real.exp (-1) := by
    rw [wF, Complex.exp_pi_mul_I]
    simp [Complex.exp_re]
  rw [h1, h2] at hre
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

private lemma nonConstantMeromorphic_wF : NonConstantMeromorphic wF := by
  rw [nonConstantMeromorphic_def]
  refine ⟨meromorphic_wF, ?_⟩
  rintro ⟨w, hw⟩
  have h0 : wF 0 = w :=
    eq_of_eventuallyEq_codiscrete_const hw differentiable_wF.continuous.continuousAt
  have hpi : wF (Real.pi * Complex.I) = w :=
    eq_of_eventuallyEq_codiscrete_const hw differentiable_wF.continuous.continuousAt
  exact wF_zero_ne_pi_mul_I (h0.trans hpi.symm)

private lemma one_sub_cexp_one_ne_zero : 1 - Complex.exp 1 ≠ 0 := by
  intro h
  have heq : Complex.exp 1 = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖Complex.exp 1‖ = 1 := by rw [heq, norm_one]
  have hre : ‖Complex.exp 1‖ = Real.exp 1 := by rw [Complex.norm_exp, Complex.one_re]
  have hlt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

private lemma one_sub_cexp_neg_one_ne_zero : 1 - Complex.exp (-1) ≠ 0 := by
  intro h
  have heq : Complex.exp (-1) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖Complex.exp (-1)‖ = 1 := by rw [heq, norm_one]
  have hre : ‖Complex.exp (-1)‖ = Real.exp (-1) := by rw [Complex.norm_exp]; simp
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma meromorphic_one_sub_cexp : Meromorphic (fun z : ℂ ↦ 1 - Complex.exp z) :=
  meromorphic_of_analyticOnNhd
    (((differentiable_const (1 : ℂ)).sub Complex.differentiable_exp).differentiableOn.analyticOnNhd
      isOpen_univ)

private lemma meromorphic_wC0 : Meromorphic wC0 :=
  meromorphic_one_sub_cexp.inv

private lemma nonConstantMeromorphic_wC0 : NonConstantMeromorphic wC0 := by
  have hpi_ne : 1 - Complex.exp (Real.pi * Complex.I) ≠ 0 := by
    rw [Complex.exp_pi_mul_I]
    norm_num
  have han1 : AnalyticAt ℂ wC0 1 :=
    (analyticAt_const.sub (Complex.differentiable_exp.analyticAt 1)).inv
      one_sub_cexp_one_ne_zero
  have hanpi : AnalyticAt ℂ wC0 (Real.pi * Complex.I) :=
    (analyticAt_const.sub (Complex.differentiable_exp.analyticAt _)).inv hpi_ne
  refine nonConstantMeromorphic_of_values meromorphic_wC0 han1 hanpi ?_
  intro heq
  have hinv := congrArg (·⁻¹) heq
  simp only [wC0, inv_inv, Complex.exp_pi_mul_I] at hinv
  have hexp : Complex.exp 1 = -1 := by linear_combination -hinv
  have hnorm : ‖Complex.exp 1‖ = 1 := by rw [hexp, norm_neg, norm_one]
  have hre : ‖Complex.exp 1‖ = Real.exp 1 := by rw [Complex.norm_exp, Complex.one_re]
  linarith [Real.one_lt_exp_iff.mpr zero_lt_one]

private lemma meromorphic_wC1 : Meromorphic wC1 := by
  have hnum : Meromorphic (fun z : ℂ ↦ -Complex.exp (-z)) :=
    meromorphic_of_analyticOnNhd
      ((Complex.differentiable_exp.comp
        differentiable_neg).neg.differentiableOn.analyticOnNhd isOpen_univ)
  change Meromorphic fun z ↦ (-Complex.exp (-z)) * wC0 z
  exact hnum.mul meromorphic_wC0

private lemma characteristic_cexp_exp_ge {r : ℝ} (hr : 1 ≤ r) :
    (1 / 3 : ℝ) * Real.exp (r / 2) ≤
      characteristic (fun z : ℂ ↦ Complex.exp (Complex.exp z)) ⊤ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.exp z)) :=
    Complex.differentiable_exp.comp Complex.differentiable_exp
  let w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_norm : ‖w‖ = r / 2 := by
    dsimp [w]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbound := posLog_norm_le_characteristic_of_differentiable hdiff w (R := r)
    (by rw [hw_norm]; linarith)
  have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by
    rw [hw_norm]; field_simp [hr_pos.ne']; ring
  have hfw : ‖Complex.exp (Complex.exp w)‖ = Real.exp (Real.exp (r / 2)) := by
    dsimp [w]
    rw [Complex.norm_exp, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hpos : Real.posLog ‖Complex.exp (Complex.exp w)‖ = Real.exp (r / 2) := by
    rw [hfw, Real.posLog_eq_log (by
      rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.one_le_exp (Real.exp_pos _).le),
      Real.log_exp]
  rw [hratio, hpos] at hbound
  linarith

private lemma characteristic_wF_ge {r : ℝ} (hr : 1 ≤ r) :
    (1 / 24 : ℝ) * r ^ 2 - Real.log 2 ≤ characteristic wF ⊤ r := by
  have hexp_exp : (1 / 3 : ℝ) * Real.exp (r / 2) ≤
      characteristic (fun z : ℂ ↦ Complex.exp (Complex.exp z)) ⊤ r :=
    characteristic_cexp_exp_ge hr
  have hshift := abs_characteristic_sub_characteristic_shift_le (a₀ := (1 : ℂ)) meromorphic_wF
    (r := r)
  have hsub : (fun z : ℂ ↦ wF z - 1) = fun z : ℂ ↦ Complex.exp (Complex.exp z) := by
    ext z; simp [wF]
  rw [hsub, norm_one, Real.posLog_one, zero_add] at hshift
  have hle : characteristic (fun z : ℂ ↦ Complex.exp (Complex.exp z)) ⊤ r - Real.log 2 ≤
      characteristic wF ⊤ r := by
    linarith [(abs_le.mp hshift).1]
  have hquad : r ^ 2 / 8 ≤ Real.exp (r / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one] at hsum
    linarith
  linarith

private lemma characteristic_wC0_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 1 ≤ r → characteristic wC0 ⊤ r ≤ r / Real.pi + C := by
  let g : ℂ → ℂ := fun z ↦ 1 - Complex.exp z
  have hg_mer : Meromorphic g := meromorphic_one_sub_cexp
  let C₀ := max |Real.log ‖g 0‖| |Real.log ‖meromorphicTrailingCoeffAt g 0‖|
  refine ⟨Real.log 2 + C₀, add_nonneg (Real.log_nonneg (by norm_num)) (le_max_of_le_left
    (abs_nonneg _)), fun {r} hr ↦ ?_⟩
  have hinv_r := characteristic_sub_characteristic_inv_le (R := r) hg_mer
  have hneg_mer : Meromorphic (-Complex.exp) := meromorphic_cexp.neg
  have hsh := abs_characteristic_sub_characteristic_shift_le (a₀ := (-1 : ℂ)) hneg_mer (r := r)
  have hsub_eq : (fun z : ℂ ↦ (-Complex.exp) z - (-1 : ℂ)) = g := by
    ext z; simp [g]; ring
  rw [hsub_eq, norm_neg, norm_one, Real.posLog_one, zero_add,
    characteristic_neg_top, characteristic_cexp_top (zero_le_one.trans hr)] at hsh
  have hg_le : characteristic g ⊤ r ≤ r / Real.pi + Real.log 2 := by
    linarith [(abs_le.mp hsh).1]
  have hwC0_eq : wC0 = g⁻¹ := rfl
  rw [hwC0_eq]
  linarith [(abs_le.mp hinv_r).1]

private lemma characteristic_wC1_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 1 ≤ r → characteristic wC1 ⊤ r ≤ 2 * (r / Real.pi) + C := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := characteristic_wC0_le
  let C₁ := max |Real.log ‖Complex.exp 0‖| |Real.log ‖meromorphicTrailingCoeffAt Complex.exp 0‖|
  refine ⟨C₁ + C₀, add_nonneg (le_max_of_le_left (abs_nonneg _)) hC₀_nn, fun {r} hr ↦ ?_⟩
  have hneg_inv : (fun z : ℂ ↦ -Complex.exp (-z)) = -(Complex.exp⁻¹) := by
    ext z; simp [Complex.exp_neg]
  have hmul_eq : wC1 = (fun z : ℂ ↦ -Complex.exp (-z)) * wC0 := by
    ext z; simp [wC1, wC0, div_eq_mul_inv]
  have hmul := characteristic_mul_top_le_add (meromorphic_cexp.inv.neg) meromorphic_wC0 hr
  rw [← hneg_inv] at hmul
  rw [hmul_eq]
  have hinv_exp := characteristic_sub_characteristic_inv_le (R := r) meromorphic_cexp
  have hneg_eq : characteristic (fun z : ℂ ↦ -Complex.exp (-z)) ⊤ r =
      characteristic Complex.exp⁻¹ ⊤ r := by
    rw [hneg_inv, characteristic_neg_top]
  rw [← hneg_eq, characteristic_cexp_top (zero_le_one.trans hr)] at hinv_exp
  have h1 : characteristic (fun z : ℂ ↦ -Complex.exp (-z)) ⊤ r ≤ r / Real.pi + C₁ := by
    linarith [(abs_le.mp hinv_exp).1]
  linarith [hC₀ hr]

private lemma isSmallErrorMeas_wF_of_linear_bound {T : ℝ → ℝ}
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 1 ≤ r → |T r| ≤ 2 * (r / Real.pi) + C) :
    IsSmallErrorMeas wF T := by
  obtain ⟨C, hC_nn, hC⟩ := hbd
  refine ⟨∅, empty_subset _, by simp, fun ε hε ↦ ?_⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set R : ℝ := max 1 (24 * (2 / Real.pi + (C + ε * Real.log 2) + 1) / ε)
  filter_upwards [eventually_ge_atTop R] with r hr _
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr2 : 24 * (2 / Real.pi + (C + ε * Real.log 2) + 1) / ε ≤ r :=
    (le_max_right _ _).trans hr
  have hT := hC hr1
  have hW := characteristic_wF_ge hr1
  have hmul : 24 * (2 / Real.pi + (C + ε * Real.log 2) + 1) ≤ ε * r :=
    (div_le_iff₀' hε).mp hr2
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hCr : C + ε * Real.log 2 ≤ (C + ε * Real.log 2) * r :=
    le_mul_of_one_le_right (add_nonneg hC_nn (mul_nonneg hε.le (Real.log_nonneg (by norm_num)))) hr1
  have h1 : (2 / Real.pi + (C + ε * Real.log 2)) * r ≤ (ε / 24) * r ^ 2 := by
    have h2 : 24 * (2 / Real.pi + (C + ε * Real.log 2)) ≤ ε * r := by linarith
    have h3 : (2 / Real.pi + (C + ε * Real.log 2)) * 24 * r ≤ ε * r * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
    linarith [show (ε / 24) * r ^ 2 = (ε * r * r) / 24 by ring]
  have hrpi : 2 * (r / Real.pi) = (2 / Real.pi) * r := by ring
  have hsq : 2 * (r / Real.pi) + C ≤ ε * ((1 / 24 : ℝ) * r ^ 2 - Real.log 2) := by
    linarith
  exact hT.trans (hsq.trans (mul_le_mul_of_nonneg_left hW hε.le))

private lemma wC0_ne_zero : wC0 ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp only [Pi.zero_apply] at h1
  exact inv_ne_zero one_sub_cexp_one_ne_zero h1

private lemma wC1_ne_zero : wC1 ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp only [Pi.zero_apply, wC1] at h1
  exact div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) one_sub_cexp_one_ne_zero h1

private lemma wQ_coeff_single_one :
    wQ.coeff (Finsupp.single (1 : Fin 2) 1) = wC1 := by
  have hd : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  rw [wQ]
  change ((MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) wC1 +
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) wC0).coeff
      (Finsupp.single (1 : Fin 2) 1)) = wC1
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  simp [hd]

private lemma wQ_coeff_single_zero :
    wQ.coeff (Finsupp.single (0 : Fin 2) 1) = wC0 := by
  have hd : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  rw [wQ]
  change ((MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) wC1 +
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) wC0).coeff
      (Finsupp.single (0 : Fin 2) 1)) = wC0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  simp [hd]

private lemma wQ_support :
    wQ.support = {Finsupp.single (1 : Fin 2) 1, Finsupp.single (0 : Fin 2) 1} := by
  have hd : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
  ext d
  rw [MvPolynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hne
    by_cases h1 : d = Finsupp.single 1 1
    · exact Or.inl h1
    · by_cases h0 : d = Finsupp.single 0 1
      · exact Or.inr h0
      · exfalso
        apply hne
        rw [wQ]
        change (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) wC1 +
          MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) wC0).coeff d = 0
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial]
        simp [Ne.symm h1, Ne.symm h0]
  · rintro (rfl | rfl)
    · rw [wQ_coeff_single_one]; exact wC1_ne_zero
    · rw [wQ_coeff_single_zero]; exact wC0_ne_zero

private lemma evalDiffPoly_wP_wF : evalDiffPoly wP wF = wF := by
  ext z
  simp [wP]

private lemma evalDiffPoly_wQ_wF : evalDiffPoly wQ wF = wC0 := by
  ext z
  rw [wQ, evalDiffPoly_add, evalDiffPoly_monomial, evalDiffPoly_monomial,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Finsupp.single_eq_same, pow_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), pow_zero, one_mul, mul_one,
    Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, deriv_wF]
  by_cases h1 : 1 - Complex.exp z = 0
  · simp [wC1, wC0, h1]
  · simp only [wC1, wC0, wF]
    have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
      rw [Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero z)]
    field_simp [h1]
    linear_combination -Complex.exp (Complex.exp z) * hexp

private lemma isSmallCoeffDiffPoly_wP : IsSmallCoeffDiffPoly wF wP := by
  rw [isSmallCoeffDiffPoly_iff]
  refine ⟨MvPolynomial.X_ne_zero 0, fun d hd ↦ ?_⟩
  rw [wP, MvPolynomial.support_X, Finset.mem_singleton] at hd
  subst hd
  have hc : wP.coeff (Finsupp.single (0 : Fin 2) 1) = fun _ ↦ (1 : ℂ) := by
    ext z
    simp [wP, MvPolynomial.coeff_X]
  rw [hc]
  refine ⟨Meromorphic.const 1, ?_, ?_⟩
  · exact not_eventuallyEq_zero_of_analyticAt_ne_zero (analyticAt_const (x := (0 : ℂ))) one_ne_zero
  · simp only [characteristic_const, norm_one, Real.posLog_one]
    exact IsSmallErrorMeas.zero wF

private lemma isSmallCoeffDiffPoly_wQ : IsSmallCoeffDiffPoly wF wQ := by
  rw [isSmallCoeffDiffPoly_iff]
  have hne : wQ ≠ 0 := by
    intro h
    have := congrArg MvPolynomial.support h
    rw [wQ_support, MvPolynomial.support_zero] at this
    exact (Finset.insert_ne_empty _ _).symm this.symm
  refine ⟨hne, fun d hd ↦ ?_⟩
  rw [wQ_support, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · rw [wQ_coeff_single_one]
    refine ⟨meromorphic_wC1, ?_, ?_⟩
    · have han1 : AnalyticAt ℂ wC1 1 := by
        have h1 : AnalyticAt ℂ (fun z : ℂ ↦ -Complex.exp (-z)) 1 :=
          (Complex.differentiable_exp.comp differentiable_neg).analyticAt 1 |>.neg
        have h2 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp z) 1 :=
          analyticAt_const.sub (Complex.differentiable_exp.analyticAt 1)
        exact h1.div h2 one_sub_cexp_one_ne_zero
      have hnz : wC1 1 ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) one_sub_cexp_one_ne_zero
      exact not_eventuallyEq_zero_of_analyticAt_ne_zero han1 hnz
    · obtain ⟨C, hC_nn, hC⟩ := characteristic_wC1_le
      exact isSmallErrorMeas_wF_of_linear_bound ⟨C, hC_nn, fun {r} hr ↦ by
        rw [abs_of_nonneg (characteristic_nonneg hr)]
        exact hC hr⟩
  · rw [wQ_coeff_single_zero]
    refine ⟨meromorphic_wC0, ?_, ?_⟩
    · have han1 : AnalyticAt ℂ wC0 1 :=
        (analyticAt_const.sub (Complex.differentiable_exp.analyticAt 1)).inv
          one_sub_cexp_one_ne_zero
      exact not_eventuallyEq_zero_of_analyticAt_ne_zero han1
        (inv_ne_zero one_sub_cexp_one_ne_zero)
    · obtain ⟨C, hC_nn, hC⟩ := characteristic_wC0_le
      exact isSmallErrorMeas_wF_of_linear_bound ⟨C, hC_nn, fun {r} hr ↦ by
        rw [abs_of_nonneg (characteristic_nonneg hr)]
        have hle := hC hr
        have hr_nn : 0 ≤ r / Real.pi := div_nonneg (zero_le_one.trans hr) Real.pi_pos.le
        linarith⟩

private lemma one_sub_cexp_meromorphicOrderAt_of_zero {z : ℂ} (hz : 1 - Complex.exp z = 0) :
    meromorphicOrderAt (fun w ↦ 1 - Complex.exp w) z = (1 : ℤ) := by
  have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 - Complex.exp w) z :=
    analyticAt_const.sub (Complex.differentiable_exp.analyticAt z)
  have hd : deriv (fun w : ℂ ↦ 1 - Complex.exp w) z ≠ 0 := by
    have hdrv : deriv (fun w : ℂ ↦ 1 - Complex.exp w) z = -Complex.exp z := by
      have h := (Complex.hasDerivAt_exp z).const_sub (1 : ℂ)
      exact h.deriv
    rw [hdrv]
    exact neg_ne_zero.mpr (Complex.exp_ne_zero z)
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd]
  rfl

private lemma divisor_wC0_le_zero : divisor wC0 univ ≤ 0 := by
  intro z
  rw [divisor_apply meromorphic_wC0.meromorphicOn (mem_univ z)]
  have hwC0 : wC0 = (fun w ↦ 1 - Complex.exp w)⁻¹ := rfl
  rw [hwC0, meromorphicOrderAt_inv]
  by_cases hz : 1 - Complex.exp z = 0
  · rw [one_sub_cexp_meromorphicOrderAt_of_zero hz]
    norm_num
  · have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 - Complex.exp w) z :=
      analyticAt_const.sub (Complex.differentiable_exp.analyticAt z)
    have hord : meromorphicOrderAt (fun w : ℂ ↦ 1 - Complex.exp w) z = (0 : ℤ) := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hz]
      simp
    rw [hord]
    simp

private lemma zeroMultiplicity_wC0_sub_one (z : ℂ) :
    zeroMultiplicity (fun w ↦ wC0 w - 1) z = 0 := by
  have hm : MeromorphicOn (fun w ↦ wC0 w - 1) univ :=
    (meromorphic_wC0.sub (Meromorphic.const 1)).meromorphicOn
  rw [zeroMultiplicity_def, divisor_apply hm (mem_univ z)]
  by_cases hz : 1 - Complex.exp z = 0
  · have h1 : meromorphicOrderAt wC0 z = (-1 : ℤ) := by
      have hw : wC0 = (fun w ↦ 1 - Complex.exp w)⁻¹ := rfl
      rw [hw, meromorphicOrderAt_inv, one_sub_cexp_meromorphicOrderAt_of_zero hz]
      rfl
    have hsub : meromorphicOrderAt (fun w ↦ wC0 w - 1) z = (-1 : ℤ) := by
      have hadd := meromorphicOrderAt_add_of_ne (meromorphic_wC0 z)
        ((Meromorphic.const (-1 : ℂ)) z)
      have hneg : meromorphicOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z = (0 : ℤ) := by
        have han1 : AnalyticAt ℂ (fun _ : ℂ ↦ (-1 : ℂ)) z := analyticAt_const
        rw [han1.meromorphicOrderAt_eq,
          han1.analyticOrderAt_eq_zero.mpr (neg_ne_zero.mpr one_ne_zero)]
        simp
      have hne' : meromorphicOrderAt wC0 z ≠ meromorphicOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z := by
        rw [h1, hneg]
        decide
      have hadd' := hadd hne'
      have hfun : (wC0 + fun _ : ℂ ↦ (-1 : ℂ)) = fun w ↦ wC0 w - 1 := by
        ext w; simp [sub_eq_add_neg]
      rw [← hfun, hadd', h1, hneg, min_eq_left (WithTop.coe_le_coe.mpr (by omega))]
    rw [hsub]
    simp
  · have han : AnalyticAt ℂ (fun w ↦ wC0 w - 1) z :=
      ((analyticAt_const.sub (Complex.differentiable_exp.analyticAt z)).inv hz).sub
        analyticAt_const
    have hnz : wC0 z - 1 ≠ 0 := by
      simp only [wC0]
      intro heq
      have hinv : (1 - Complex.exp z)⁻¹ = 1 := sub_eq_zero.mp heq
      have h1 : 1 - Complex.exp z = 1 := by
        calc 1 - Complex.exp z = ((1 - Complex.exp z)⁻¹)⁻¹ := (inv_inv _).symm
          _ = 1⁻¹ := by rw [hinv]
          _ = 1 := inv_one
      exact Complex.exp_ne_zero z (by linear_combination -h1)
    have hord : meromorphicOrderAt (fun w ↦ wC0 w - 1) z = (0 : ℤ) := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hnz]
      simp
    rw [hord]
    simp

private lemma witness_all_hypotheses :
    NonConstantMeromorphic wF ∧
    IsSmallFunction wF wA ∧
    ¬ (wA =ᶠ[codiscrete ℂ] 0) ∧
    IsSmallCoeffDiffPoly wF wP ∧
    IsSmallCoeffDiffPoly wF wQ ∧
    NonConstantMeromorphic (evalDiffPoly wP wF) ∧
    NonConstantMeromorphic (evalDiffPoly wQ wF) ∧
    NonConstantMeromorphic (fun z ↦ evalDiffPoly wP wF z / wA z) ∧
    NonConstantMeromorphic (fun z ↦ evalDiffPoly wQ wF z / wA z) ∧
    1 ≤ lowerDeg wQ ∧
    ContainsDeriv wQ ∧
    EachMonomialHasF wP ∧
    ¬ ContainsDeriv wP ∧
    1 ≤ lowerDeg wP ∧
    ShareSmallFunTruncatedIM ⊤ wA (evalDiffPoly wP wF) (evalDiffPoly wQ wF) ∧
    HasInfiniteLinearMeasure (Set.Ici 4) ∧
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    IsSmallErrorMeas (evalDiffPoly wQ wF) (fun _ ↦ 0) ∧
    (∀ r ∈ Set.Ici (4 : ℝ),
      4 * truncatedLogCounting wF ⊤ r +
        truncatedOrderCounting 2 (evalDiffPoly wQ wF) 0 r +
        2 * truncatedLogCounting (evalDiffPoly wQ wF) 0 r +
        truncatedLogCounting (deriv (fun z ↦ evalDiffPoly wP wF z / wA z)) 0 r +
        reducedCountingNeVal
          (deriv (fun z ↦ evalDiffPoly wP wF z / wA z))
          (fun z ↦ evalDiffPoly wP wF z / wA z) 0 0 r <
        (1 / 2 : ℝ) * characteristic (evalDiffPoly wQ wF) ⊤ r + (0 : ℝ)) := by
  have hPnc : NonConstantMeromorphic (evalDiffPoly wP wF) := by
    rw [evalDiffPoly_wP_wF]
    exact nonConstantMeromorphic_wF
  have hQnc : NonConstantMeromorphic (evalDiffPoly wQ wF) := by
    rw [evalDiffPoly_wQ_wF]
    exact nonConstantMeromorphic_wC0
  have hFnc : NonConstantMeromorphic (fun z ↦ evalDiffPoly wP wF z / wA z) := by
    simpa only [wA, div_one] using hPnc
  have hGnc : NonConstantMeromorphic (fun z ↦ evalDiffPoly wQ wF z / wA z) := by
    simpa only [wA, div_one] using hQnc
  refine ⟨nonConstantMeromorphic_wF, ?_, ?_, isSmallCoeffDiffPoly_wP, isSmallCoeffDiffPoly_wQ,
    hPnc, hQnc, hFnc, hGnc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, IsSmallErrorMeas.zero _, ?_⟩
  · rw [isSmallFunction_def]
    refine ⟨Meromorphic.const 1, ?_⟩
    rw [show wA = fun _ ↦ (1 : ℂ) from rfl, characteristic_const, norm_one, Real.posLog_one]
    exact IsSmallErrorMeas.zero wF
  · exact not_eventuallyEq_zero_of_analyticAt_ne_zero (analyticAt_const (x := (0 : ℂ))) one_ne_zero
  · rw [lowerDeg_def]
    have hne : wQ.support.Nonempty := ⟨Finsupp.single (1 : Fin 2) 1, by
      rw [wQ_support]; exact Finset.mem_insert_self _ _⟩
    rw [dite_eq_left hne]
    refine Finset.le_inf' _ _ fun d hd ↦ ?_
    rw [wQ_support, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp
  · rw [containsDeriv_iff]
    refine ⟨Finsupp.single (1 : Fin 2) 1, ?_, 1, by simp, by simp⟩
    rw [wQ_support]
    exact Finset.mem_insert_self _ _
  · rw [eachMonomialHasF_iff]
    intro d hd
    rw [wP, MvPolynomial.support_X, Finset.mem_singleton] at hd
    subst hd
    simp
  · rw [containsDeriv_iff]
    rintro ⟨d, hd, i, hi, hdi⟩
    rw [wP, MvPolynomial.support_X, Finset.mem_singleton] at hd
    subst hd
    have hi0 : i ≠ 0 := fun h0 ↦ by simp [h0] at hi
    simp [hi0.symm] at hdi
  · rw [lowerDeg_def]
    have hsup : wP.support = {Finsupp.single (0 : Fin 2) 1} := by
      rw [wP, MvPolynomial.support_X]
    have hne : wP.support.Nonempty := by rw [hsup]; exact Finset.singleton_nonempty _
    rw [dite_eq_left hne]
    simp only [hsup, Finset.inf'_singleton, monomialDeg_single, le_refl]
  · rw [shareSmallFunTruncatedIM_def, shareTruncatedIM_iff]
    intro z
    rw [evalDiffPoly_wP_wF, evalDiffPoly_wQ_wF, valMult_zero, valMult_zero]
    have hp : zeroMultiplicity (fun w ↦ wF w - wA w) z = 0 := by
      have heq : (fun w ↦ wF w - wA w) = fun w ↦ Complex.exp (Complex.exp w) := by
        ext w; simp [wF, wA]
      have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (Complex.exp w)) univ :=
        (Complex.differentiable_exp.comp Complex.differentiable_exp).differentiableOn.analyticOnNhd
          isOpen_univ
      rw [zeroMultiplicity_def, heq,
        divisor_eq_zero_of_analyticOnNhd_ne_zero han fun w ↦ Complex.exp_ne_zero _]
      simp
    have hq : zeroMultiplicity (fun w ↦ wC0 w - wA w) z = 0 := by
      have heq : (fun w ↦ wC0 w - wA w) = fun w ↦ wC0 w - 1 := by
        ext w; simp [wA]
      rw [heq, zeroMultiplicity_wC0_sub_one z]
    rw [hp, hq]
  · rw [hasInfiniteLinearMeasure_def]
    refine ⟨fun r hr ↦ lt_of_lt_of_le (by norm_num) (mem_Ici.mp hr), Real.volume_Ici⟩
  · intro r hr
    have hr4 : 4 ≤ r := mem_Ici.mp hr
    have hr1 : 1 ≤ r := by linarith
    have htop_wF : truncatedLogCounting wF ⊤ r = 0 := by
      rw [truncatedLogCounting_top, divisor_negPart_eq_zero_of_analyticOnNhd analyticOnNhd_wF,
        Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
        map_zero, Pi.zero_apply]
    have hpos_wC0 : (divisor wC0 univ)⁺ = 0 := posPart_eq_zero.mpr divisor_wC0_le_zero
    have hN2_wC0 : truncatedOrderCounting 2 wC0 0 r = 0 := by
      rw [truncatedOrderCounting_def, valDivisor_zero, hpos_wC0,
        Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
    have hN1_wC0 : truncatedLogCounting wC0 0 r = 0 := by
      rw [truncatedLogCounting_zero, hpos_wC0, Function.locallyFinsuppWithin.truncate₁,
        Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
    have hderiv_eq : (deriv (fun z ↦ wF z / wA z)) = deriv wF := by
      ext z; simp [wA]
    have hdiv_deriv : divisor (deriv wF) univ = 0 := by
      have heq : deriv wF = fun z ↦ Complex.exp z * Complex.exp (Complex.exp z) :=
        funext deriv_wF
      have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.exp z * Complex.exp (Complex.exp z)) univ :=
        (Complex.differentiable_exp.mul (Complex.differentiable_exp.comp
          Complex.differentiable_exp)).differentiableOn.analyticOnNhd isOpen_univ
      rw [heq]
      exact divisor_eq_zero_of_analyticOnNhd_ne_zero han fun z ↦
        mul_ne_zero (Complex.exp_ne_zero z) (Complex.exp_ne_zero _)
    have hN1_deriv : truncatedLogCounting (deriv (fun z ↦ wF z / wA z)) 0 r = 0 := by
      rw [hderiv_eq, truncatedLogCounting_zero, hdiv_deriv, posPart_zero,
        Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
        map_zero, Pi.zero_apply]
    have hNne_deriv : reducedCountingNeVal (deriv (fun z ↦ wF z / wA z))
        (fun z ↦ wF z / wA z) 0 0 r = 0 := by
      rw [reducedCountingNeVal_def, hderiv_eq, valDivisor_zero, hdiv_deriv, posPart_zero,
        filterDivisor_eq_zero_of_pointwise (fun _ _ ↦ rfl),
        Function.locallyFinsuppWithin.truncate₁, Function.locallyFinsuppWithin.truncate_zero,
        map_zero, Pi.zero_apply]
    rw [evalDiffPoly_wP_wF, evalDiffPoly_wQ_wF, htop_wF, hN2_wC0, hN1_wC0, hN1_deriv, hNne_deriv]
    have hlog_le : Real.log r ≤ characteristic wC0 ⊤ r := by
      have h1 : Function.locallyFinsuppWithin.single (0 : ℂ) (1 : ℤ) ≤
          (divisor (fun w ↦ 1 - Complex.exp w) univ)⁺ := by
        intro z
        rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def]
        by_cases hz : z = 0
        · subst hz
          rw [divisor_apply meromorphic_one_sub_cexp.meromorphicOn (mem_univ 0),
            one_sub_cexp_meromorphicOrderAt_of_zero (by simp)]
          simp
        · simp [Function.locallyFinsuppWithin.single_apply, hz]
      have hcnt : Real.log r ≤ ValueDistribution.logCounting wC0 ⊤ r := by
        have hw : wC0 = (fun w ↦ 1 - Complex.exp w)⁻¹ := rfl
        rw [hw, ValueDistribution.logCounting_inv, ValueDistribution.logCounting_zero]
        have hs := Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const
          (e := (0 : ℂ)) (n := (1 : ℤ)) (r := r) (by simp; linarith)
        simp only [Int.cast_one, one_mul, norm_zero, Real.log_zero, sub_zero] at hs
        rw [← hs]
        exact Function.locallyFinsuppWithin.logCounting_le h1 hr1
      have hprox : 0 ≤ proximity wC0 ⊤ r := (proximity_nonneg : (0 : ℝ → ℝ) ≤ proximity wC0 ⊤) r
      have hchar : characteristic wC0 ⊤ r =
          proximity wC0 ⊤ r + ValueDistribution.logCounting wC0 ⊤ r := rfl
      linarith
    have hlog_pos : 0 < Real.log r := Real.log_pos (by linarith)
    linarith

private lemma witness_not_cond_a :
    ¬ ∃ c : ℂ, c ≠ 0 ∧
      (fun z ↦ (evalDiffPoly wQ wF z - wA z) / (evalDiffPoly wP wF z - wA z)) =ᶠ[codiscrete ℂ]
        fun _ ↦ c := by
  rintro ⟨c, _, hc⟩
  let g : ℂ → ℂ := fun z ↦ (wC0 z - 1) / (wF z - 1)
  have hg_eq : (fun z ↦ (evalDiffPoly wQ wF z - wA z) / (evalDiffPoly wP wF z - wA z)) = g := by
    ext z; simp [g, evalDiffPoly_wQ_wF, evalDiffPoly_wP_wF, wA]
  rw [hg_eq] at hc
  have hcont1 : ContinuousAt g 1 := by
    have ha : ContinuousAt (fun z ↦ wC0 z - 1) 1 :=
      ((continuousAt_const.sub Complex.continuous_exp.continuousAt).inv₀
        one_sub_cexp_one_ne_zero).sub continuousAt_const
    have hb : ContinuousAt (fun z ↦ wF z - 1) 1 :=
      differentiable_wF.continuous.continuousAt.sub continuousAt_const
    exact ha.div hb (by simp [wF, Complex.exp_ne_zero])
  have hcontm1 : ContinuousAt g (-1) := by
    have ha : ContinuousAt (fun z ↦ wC0 z - 1) (-1) :=
      ((continuousAt_const.sub Complex.continuous_exp.continuousAt).inv₀
        one_sub_cexp_neg_one_ne_zero).sub continuousAt_const
    have hb : ContinuousAt (fun z ↦ wF z - 1) (-1) :=
      differentiable_wF.continuous.continuousAt.sub continuousAt_const
    exact ha.div hb (by simp [wF, Complex.exp_ne_zero])
  have hg1 : g 1 = c := eq_of_eventuallyEq_codiscrete_const hc hcont1
  have hgm1 : g (-1) = c := eq_of_eventuallyEq_codiscrete_const hc hcontm1
  have hre : (g 1).re = (g (-1)).re := congrArg Complex.re (hg1.trans hgm1.symm)
  have hre1 : (g 1).re = Real.exp 1 / ((1 - Real.exp 1) * Real.exp (Real.exp 1)) := by
    have hval : g 1 = ((Real.exp 1 / ((1 - Real.exp 1) * Real.exp (Real.exp 1)) : ℝ) : ℂ) := by
      simp only [g, wC0, wF]
      have hne1 : (1 - Complex.exp 1 : ℂ) ≠ 0 := one_sub_cexp_one_ne_zero
      push_cast
      field_simp [hne1]
      ring
    rw [hval, Complex.ofReal_re]
  have hrem1 : (g (-1)).re = Real.exp (-1) / ((1 - Real.exp (-1)) * Real.exp (Real.exp (-1))) := by
    have hval : g (-1) =
        ((Real.exp (-1) / ((1 - Real.exp (-1)) * Real.exp (Real.exp (-1))) : ℝ) : ℂ) := by
      simp only [g, wC0, wF]
      have hne1 : (1 - Complex.exp (-1) : ℂ) ≠ 0 := one_sub_cexp_neg_one_ne_zero
      push_cast
      field_simp [hne1]
      ring
    rw [hval, Complex.ofReal_re]
  have hlt0 : (g 1).re < 0 := by
    rw [hre1]
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact div_neg_of_pos_of_neg (Real.exp_pos 1)
      (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
  have hgt0 : 0 < (g (-1)).re := by
    rw [hrem1]
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_pos (Real.exp_pos _) (mul_pos (by linarith) (Real.exp_pos _))
  linarith

private lemma witness_not_cond_b :
    ¬ ∃ d : ℂ, d ≠ 0 ∧
      (fun z ↦ evalDiffPoly wP wF z * evalDiffPoly wQ wF z -
        wA z * evalDiffPoly wQ wF z * (1 + d)) =ᶠ[codiscrete ℂ] fun z ↦ -d * wA z ^ 2 := by
  rintro ⟨d, _, hd⟩
  let h : ℂ → ℂ := fun z ↦ wF z * wC0 z - wC0 z * (1 + d) + d
  have hh_eq : h =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) := by
    refine hd.mono fun z hz ↦ ?_
    simp only [evalDiffPoly_wP_wF, evalDiffPoly_wQ_wF, wA, one_mul, one_pow, mul_one] at hz
    simp only [h, hz]
    ring
  have hne_pi : 1 - Complex.exp (Real.pi * Complex.I) ≠ 0 := by
    rw [Complex.exp_pi_mul_I]
    norm_num
  have hcont_pi : ContinuousAt h (Real.pi * Complex.I) := by
    have hc : ContinuousAt wC0 (Real.pi * Complex.I) :=
      (continuousAt_const.sub Complex.continuous_exp.continuousAt).inv₀ hne_pi
    exact ((differentiable_wF.continuous.continuousAt.mul hc).sub
      (hc.mul continuousAt_const)).add continuousAt_const
  have hcont_1 : ContinuousAt h 1 := by
    have hc : ContinuousAt wC0 1 :=
      (continuousAt_const.sub Complex.continuous_exp.continuousAt).inv₀ one_sub_cexp_one_ne_zero
    exact ((differentiable_wF.continuous.continuousAt.mul hc).sub
      (hc.mul continuousAt_const)).add continuousAt_const
  have hpi : h (Real.pi * Complex.I) = 0 := eq_of_eventuallyEq_codiscrete_const hh_eq hcont_pi
  have h1 : h 1 = 0 := eq_of_eventuallyEq_codiscrete_const hh_eq hcont_1
  have hd_eq : d = -Complex.exp (-1) := by
    simp only [h, wF, wC0, Complex.exp_pi_mul_I] at hpi
    have h2 : (1 - (-1 : ℂ))⁻¹ = 1 / 2 := by norm_num
    rw [h2] at hpi
    linear_combination 2 * hpi
  simp only [h, wF, wC0, hd_eq] at h1
  have h1' : Complex.exp (Complex.exp 1) + Complex.exp (-1) * Complex.exp 1 = 0 := by
    have hmul := congrArg (· * (1 - Complex.exp 1)) h1
    rw [zero_mul] at hmul
    field_simp [one_sub_cexp_one_ne_zero] at hmul
    linear_combination hmul
  have hexp1 : Complex.exp (-1) * Complex.exp 1 = 1 := by
    rw [Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero 1)]
  rw [hexp1] at h1'
  have hre := congrArg Complex.re h1'
  have hre_pos : 0 < (Complex.exp (Complex.exp 1) + 1).re := by
    have hce : (Complex.exp (Complex.exp 1)).re = Real.exp (Real.exp 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [Complex.add_re, hce, Complex.one_re]
    linarith [Real.exp_pos (Real.exp 1)]
  rw [hre, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-! ### Public Non-Vacuity and Refutation Theorems -/

/-- Standing-hypothesis non-vacuity for Theorem 1.1 (`main.tex`,
lines 138–142), witnessed by `f(z) = 1 + exp (exp z)`, `a = 1`, `P = X 0`, `Q` a linear
combination of `f'` and `f`, `m = ⊤`, `λ = 1 / 2`, `I = Ici 4`, and `S = 0`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (f a : ℂ → ℂ) (k : ℕ) (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
      (m : ℕ∞) (lam : ℝ) (I : Set ℝ) (S : ℝ → ℝ),
      NonConstantMeromorphic f ∧
      IsSmallFunction f a ∧
      ¬ (a =ᶠ[codiscrete ℂ] 0) ∧
      IsSmallCoeffDiffPoly f P ∧
      IsSmallCoeffDiffPoly f Q ∧
      NonConstantMeromorphic (evalDiffPoly P f) ∧
      NonConstantMeromorphic (evalDiffPoly Q f) ∧
      NonConstantMeromorphic (fun z ↦ evalDiffPoly P f z / a z) ∧
      NonConstantMeromorphic (fun z ↦ evalDiffPoly Q f z / a z) ∧
      1 ≤ lowerDeg P ∧
      1 ≤ lowerDeg Q ∧
      ContainsDeriv Q ∧
      EachMonomialHasF P ∧
      ¬ ContainsDeriv P ∧
      1 ≤ m ∧
      ShareSmallFunTruncatedIM m a (evalDiffPoly P f) (evalDiffPoly Q f) ∧
      HasInfiniteLinearMeasure I ∧
      (0 < lam ∧ lam < 1) ∧
      IsSmallErrorMeas (evalDiffPoly Q f) S ∧
      ∀ r ∈ I,
        4 * truncatedLogCounting f ⊤ r +
          truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
          2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
          truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / a z)) 0 r +
          reducedCountingNeVal
            (deriv (fun z ↦ evalDiffPoly P f z / a z))
            (fun z ↦ evalDiffPoly P f z / a z) 0 0 r <
          lam * characteristic (evalDiffPoly Q f) ⊤ r + S r := by
  obtain ⟨hf, ha, hanz, hP, hQ, hPnc, hQnc, hFnc, hGnc, hQdeg, hQd, hPf, hPnd, hPdeg,
    hsh, hI, hlam, hS, hineq⟩ := witness_all_hypotheses
  exact ⟨wF, wA, 1, wP, wQ, ⊤, 1 / 2, Set.Ici 4, fun _ ↦ 0,
    hf, ha, hanz, hP, hQ, hPnc, hQnc, hFnc, hGnc, hPdeg, hQdeg, hQd, hPf, hPnd,
    le_top, hsh, hI, hlam, hS, hineq⟩

/-- Formal refutation of Theorem 1.1 (`\label{t1}` in
`main.tex`, lines 139–142) under all standing and local
hypotheses. -/
theorem refutes_theorem_1_1 :
    ¬ ∀ (f a : ℂ → ℂ) (k : ℕ) (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
        (m : ℕ∞) (lam : ℝ) (I : Set ℝ) (S : ℝ → ℝ),
      NonConstantMeromorphic f →
      IsSmallFunction f a →
      ¬ (a =ᶠ[codiscrete ℂ] 0) →
      IsSmallCoeffDiffPoly f P →
      IsSmallCoeffDiffPoly f Q →
      NonConstantMeromorphic (evalDiffPoly P f) →
      NonConstantMeromorphic (evalDiffPoly Q f) →
      NonConstantMeromorphic (fun z ↦ evalDiffPoly P f z / a z) →
      NonConstantMeromorphic (fun z ↦ evalDiffPoly Q f z / a z) →
      1 ≤ lowerDeg P →
      1 ≤ lowerDeg Q →
      ContainsDeriv Q →
      1 ≤ m →
      ShareSmallFunTruncatedIM m a (evalDiffPoly P f) (evalDiffPoly Q f) →
      HasInfiniteLinearMeasure I →
      0 < lam →
      lam < 1 →
      IsSmallErrorMeas (evalDiffPoly Q f) S →
      (∀ r ∈ I,
        4 * truncatedLogCounting f ⊤ r +
          truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
          2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
          truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / a z)) 0 r +
          reducedCountingNeVal
            (deriv (fun z ↦ evalDiffPoly P f z / a z))
            (fun z ↦ evalDiffPoly P f z / a z) 0 0 r <
          lam * characteristic (evalDiffPoly Q f) ⊤ r + S r) →
      (∃ c : ℂ, c ≠ 0 ∧
        (fun z ↦ (evalDiffPoly Q f z - a z) / (evalDiffPoly P f z - a z)) =ᶠ[codiscrete ℂ]
          fun _ ↦ c) ∨
      (∃ d : ℂ, d ≠ 0 ∧
        (fun z ↦ evalDiffPoly P f z * evalDiffPoly Q f z -
          a z * evalDiffPoly Q f z * (1 + d)) =ᶠ[codiscrete ℂ] fun z ↦ -d * a z ^ 2) := by
  intro hthm
  obtain ⟨hf, ha, hanz, hP, hQ, hPnc, hQnc, hFnc, hGnc, hQdeg, hQd, _, _, hPdeg,
    hsh, hI, hlam, hS, hineq⟩ := witness_all_hypotheses
  rcases hthm wF wA 1 wP wQ ⊤ (1 / 2) (Set.Ici 4) (fun _ ↦ 0)
    hf ha hanz hP hQ hPnc hQnc hFnc hGnc hPdeg hQdeg hQd le_top hsh hI
    hlam.1 hlam.2 hS hineq with ha | hb
  · exact witness_not_cond_a ha
  · exact witness_not_cond_b hb

/-- Formal refutation of Theorem 1.1 under condition (i) (`EachMonomialHasF P ∧ ¬ ContainsDeriv P`,
`1 ≤ lowerDeg P`) in `main.tex` (lines 139–142). -/
theorem refutes_theorem_1_1_with_condition_i :
    ¬ ∀ (f a : ℂ → ℂ) (k : ℕ) (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
        (m : ℕ∞) (lam : ℝ) (I : Set ℝ) (S : ℝ → ℝ),
      NonConstantMeromorphic f →
      IsSmallFunction f a →
      ¬ (a =ᶠ[codiscrete ℂ] 0) →
      IsSmallCoeffDiffPoly f P →
      IsSmallCoeffDiffPoly f Q →
      NonConstantMeromorphic (evalDiffPoly P f) →
      NonConstantMeromorphic (evalDiffPoly Q f) →
      NonConstantMeromorphic (fun z ↦ evalDiffPoly P f z / a z) →
      NonConstantMeromorphic (fun z ↦ evalDiffPoly Q f z / a z) →
      1 ≤ lowerDeg P →
      1 ≤ lowerDeg Q →
      ContainsDeriv Q →
      EachMonomialHasF P →
      ¬ ContainsDeriv P →
      1 ≤ m →
      ShareSmallFunTruncatedIM m a (evalDiffPoly P f) (evalDiffPoly Q f) →
      HasInfiniteLinearMeasure I →
      0 < lam →
      lam < 1 →
      IsSmallErrorMeas (evalDiffPoly Q f) S →
      (∀ r ∈ I,
        4 * truncatedLogCounting f ⊤ r +
          truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
          2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
          truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / a z)) 0 r +
          reducedCountingNeVal
            (deriv (fun z ↦ evalDiffPoly P f z / a z))
            (fun z ↦ evalDiffPoly P f z / a z) 0 0 r <
          lam * characteristic (evalDiffPoly Q f) ⊤ r + S r) →
      ∃ c : ℂ, c ≠ 0 ∧
        (fun z ↦ (evalDiffPoly Q f z - a z) / (evalDiffPoly P f z - a z)) =ᶠ[codiscrete ℂ]
          fun _ ↦ c := by
  intro hthm
  obtain ⟨hf, ha, hanz, hP, hQ, hPnc, hQnc, hFnc, hGnc, hQdeg, hQd, hPf, hPnd, hPdeg,
    hsh, hI, hlam, hS, hineq⟩ := witness_all_hypotheses
  exact witness_not_cond_a (hthm wF wA 1 wP wQ ⊤ (1 / 2) (Set.Ici 4) (fun _ ↦ 0)
    hf ha hanz hP hQ hPnc hQnc hFnc hGnc hPdeg hQdeg hQd hPf hPnd le_top hsh hI
    hlam.1 hlam.2 hS hineq)

/-- Formal refutation of Remark 1.1 (`\label{r1.1}` in
`main.tex`, line 143): `m = ⊤` (`ShareSmallFunIM`) together with
condition (i) does not yield conclusion (a). -/
theorem refutes_remark_1_1 :
    ¬ ∀ (f a : ℂ → ℂ) (k : ℕ) (P Q : MvPolynomial (Fin (k + 1)) (ℂ → ℂ))
        (lam : ℝ) (I : Set ℝ) (S : ℝ → ℝ),
      NonConstantMeromorphic f →
      IsSmallFunction f a →
      ¬ (a =ᶠ[codiscrete ℂ] 0) →
      IsSmallCoeffDiffPoly f P →
      IsSmallCoeffDiffPoly f Q →
      NonConstantMeromorphic (evalDiffPoly P f) →
      NonConstantMeromorphic (evalDiffPoly Q f) →
      NonConstantMeromorphic (fun z ↦ evalDiffPoly P f z / a z) →
      NonConstantMeromorphic (fun z ↦ evalDiffPoly Q f z / a z) →
      1 ≤ lowerDeg P →
      1 ≤ lowerDeg Q →
      ContainsDeriv Q →
      EachMonomialHasF P →
      ¬ ContainsDeriv P →
      ShareSmallFunIM a (evalDiffPoly P f) (evalDiffPoly Q f) →
      HasInfiniteLinearMeasure I →
      0 < lam →
      lam < 1 →
      IsSmallErrorMeas (evalDiffPoly Q f) S →
      (∀ r ∈ I,
        4 * truncatedLogCounting f ⊤ r +
          truncatedOrderCounting 2 (evalDiffPoly Q f) 0 r +
          2 * truncatedLogCounting (evalDiffPoly Q f) 0 r +
          truncatedLogCounting (deriv (fun z ↦ evalDiffPoly P f z / a z)) 0 r +
          reducedCountingNeVal
            (deriv (fun z ↦ evalDiffPoly P f z / a z))
            (fun z ↦ evalDiffPoly P f z / a z) 0 0 r <
          lam * characteristic (evalDiffPoly Q f) ⊤ r + S r) →
      ∃ c : ℂ, c ≠ 0 ∧
        (fun z ↦ (evalDiffPoly Q f z - a z) / (evalDiffPoly P f z - a z)) =ᶠ[codiscrete ℂ]
          fun _ ↦ c := by
  intro hrem
  obtain ⟨hf, ha, hanz, hP, hQ, hPnc, hQnc, hFnc, hGnc, hQdeg, hQd, hPf, hPnd, hPdeg,
    hsh, hI, hlam, hS, hineq⟩ := witness_all_hypotheses
  exact witness_not_cond_a (hrem wF wA 1 wP wQ (1 / 2) (Set.Ici 4) (fun _ ↦ 0)
    hf ha hanz hP hQ hPnc hQnc hFnc hGnc hPdeg hQdeg hQd hPf hPnd hsh hI
    hlam.1 hlam.2 hS hineq)

end Papers.arxiv_1608_02543
