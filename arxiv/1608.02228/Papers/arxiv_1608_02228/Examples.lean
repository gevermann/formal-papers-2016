module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Banerjee, Bikash Chakraborty,
   "Further investigations on a question of Zhang and Lü", arXiv:1608.02228v2,
   https://arxiv.org/abs/1608.02228, DOI: https://doi.org/10.1515/aupcsm-2015-0008. Original
   paper copyright (c) 2016 Abhijit Banerjee, Bikash Chakraborty, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1608_02228.Defs
public import Papers.arxiv_1608_02228.DiffPolynomials
public import Papers.arxiv_1608_02228.LemmasBasic
public import Papers.arxiv_1608_02228.RationalDichotomy
public import Papers.arxiv_1608_02228.RationalSmallError
public import Papers.arxiv_1608_02228.SecondMainSmallError
public import Papers.arxiv_1608_02228.SharingDefs

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.PosLog
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Examples 1.1–1.3 for Banerjee--Chakraborty (arXiv:1608.02228v2)

Formalizes the three Section 1 sharpness and necessity examples illustrating Theorem 1.1:
* Example 1.1 (`ex1_f`, `example_1_1`): `f(z) = exp(exp z)` and `M[f] = f'` share `0` and `∞`
  CM and satisfy all three deficiency conditions `(1.15)`–`(1.17)`, yet `f ≢ f'`, showing
  necessity of `a(z) ≢ 0, ∞`.
* Example 1.2 (`ex2_f`, `ex2_a`, `example_1_2`): for `A, B ≠ 0`, `f(z) = A e^z + B e^{-z}` and
  `M[f] = f''` share `a(z) = z⁻¹` CM and satisfy `M[f] ≡ f`, while all three deficiency
  conditions `(1.15)`–`(1.17)` fail strictly (`Θ(∞, f) = 1`, `Θ(0, f) = δ_p(0, f) = 0`),
  showing the deficiency conditions are sufficient but not necessary.
* Example 1.3 (`ex3_P`, `ex3_f`, `ex3_M`, `example_1_3`): `f(z) = e^z`, `P[f] = f^2 + 2 f`, and
  `M[f] = f'''` satisfy `P[f] + 1 = (M[f] + 1)^2` so `P[f]` and `M[f]` share `(-1, 0)` and
  `(1.17)` holds, yet `P[f] ≢ M[f]`, showing `f^n` cannot be replaced by a general polynomial
  in the IM sharing (`l = 0`) case.

## Main declarations

* `Papers.arxiv_1608_02228.derivMonomial`
* `Papers.arxiv_1608_02228.ex1_f`, `Papers.arxiv_1608_02228.example_1_1`
* `Papers.arxiv_1608_02228.ex2_f`, `Papers.arxiv_1608_02228.ex2_a`,
  `Papers.arxiv_1608_02228.example_1_2`
* `Papers.arxiv_1608_02228.ex3_P`, `Papers.arxiv_1608_02228.ex3_f`,
  `Papers.arxiv_1608_02228.ex3_M`, `Papers.arxiv_1608_02228.example_1_3`

## Source correspondence

* `main.tex` (`arXiv:1608.02228v2`, lines 182–194):
  - Example 1.1 (`main.tex:183-185`): `ex1_f`, `example_1_1`.
  - Example 1.2 (`main.tex:187-190`): `ex2_f`, `ex2_a`, `example_1_2`.
  - Example 1.3 (`main.tex:192-194`): `ex3_P`, `ex3_f`, `ex3_M`, `example_1_3`.

## Formalization notes

None in this module; see `README.md`.
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology ValueDistribution
open scoped ENNReal

namespace Papers.arxiv_1608_02228

/-! ### Common Derivative Monomial and Entire-Function Divisor Utilities -/

/-- Pure `k`-th derivative differential monomial `M[f] = f^{(k)}`. -/
def derivMonomial (k : ℕ) : DiffMonomial where
  order := k
  exp i := if i = k then 1 else 0
  exp_eq_zero_of_lt {_i} hi := ite_eq_right hi.ne'

@[simp] theorem derivMonomial_order (k : ℕ) : (derivMonomial k).order = k := by rfl
@[simp] theorem derivMonomial_exp (k i : ℕ) :
    (derivMonomial k).exp i = if i = k then 1 else 0 := by rfl

@[simp] theorem derivMonomial_degree (k : ℕ) : (derivMonomial k).degree = 1 := by
  rw [DiffMonomial.degree_def, derivMonomial_order]; simp

@[simp] theorem derivMonomial_weight (k : ℕ) : (derivMonomial k).weight = k + 1 := by
  rw [DiffMonomial.weight_def, derivMonomial_order]
  have hterm : ∀ i : ℕ, (i + 1) * (if i = k then 1 else 0) = if i = k then i + 1 else 0 :=
    fun i ↦ by split_ifs <;> simp
  simp [hterm]

@[simp] theorem derivMonomial_lambda (k : ℕ) : (derivMonomial k).lambda = k := by
  rw [DiffMonomial.lambda_def, derivMonomial_weight, derivMonomial_degree]; omega

theorem derivMonomial_eval_def (k : ℕ) (f : ℂ → ℂ) :
    (derivMonomial k).eval f = iteratedDeriv k f := by
  ext z
  rw [DiffMonomial.eval_apply, derivMonomial_order,
    Finset.prod_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk)]
  simp

theorem derivMonomial_eval_apply (k : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    (derivMonomial k).eval f z = iteratedDeriv k f z := by rw [derivMonomial_eval_def]

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f := fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma not_eventuallyEq_codiscrete_of_continuous {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) {z : ℂ} (hne : f z ≠ g z) :
    ¬ f =ᶠ[codiscrete ℂ] g := by
  intro hfg
  have h1 : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hne (tendsto_nhds_unique (h1.congr' (mem_codiscrete_iff_forall_mem_nhdsNE.mp hfg z)) h2)

private lemma not_const_codiscrete_of_continuous {f : ℂ → ℂ} (hf : Continuous f)
    {z₁ z₂ : ℂ} (hne : f z₁ ≠ f z₂) :
    ¬ ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  by_cases hc1 : f z₁ = c
  · exact not_eventuallyEq_codiscrete_of_continuous hf continuous_const (hc1 ▸ hne.symm) hc
  · exact not_eventuallyEq_codiscrete_of_continuous hf continuous_const hc1 hc

private lemma valDivisor_top_eq_zero_of_differentiable {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : valDivisor f ⊤ = 0 := by
  rw [valDivisor_top, negPart_eq_zero]
  intro z
  rw [divisor_apply (meromorphic_of_differentiable hf).meromorphicOn (mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr (hf.analyticAt z).meromorphicOrderAt_nonneg

private lemma valDivisor_coe_eq_zero_of_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a₀ : ℂ} (hne : ∀ z : ℂ, f z ≠ a₀) : valDivisor f (a₀ : WithTop ℂ) = 0 := by
  have hsub := hf.sub_const a₀
  rw [valDivisor_coe, posPart_eq_zero]
  intro z
  have han : AnalyticAt ℂ (fun w ↦ f w - a₀) z := hsub.analyticAt z
  have hord : meromorphicOrderAt (fun w ↦ f w - a₀) z = 0 := by
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (hne z))]
    simp
  rw [divisor_apply (meromorphic_of_differentiable hsub).meromorphicOn (mem_univ z), hord]
  simp

private lemma truncatedLogCounting_eq_zero_of_valDivisor_eq_zero {f : ℂ → ℂ}
    {a : WithTop ℂ} (hval : valDivisor f a = 0) (r : ℝ) :
    truncatedLogCounting f a r = 0 := by
  rw [← pTruncatedLogCounting_one, pTruncatedLogCounting_eq_truncate_logCounting, hval,
    Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]

private lemma deficiencyP_eq_one_of_valDivisor_eq_zero {f : ℂ → ℂ} {a : WithTop ℂ}
    (hval : valDivisor f a = 0) (p : ℕ) : deficiencyP p a f = 1 := by
  have hcnt : ∀ r : ℝ, pTruncatedLogCounting f a p r = 0 := fun r ↦ by
    rw [pTruncatedLogCounting_eq_truncate_logCounting, hval,
      Function.locallyFinsuppWithin.truncate_zero, map_zero, Pi.zero_apply]
  rw [deficiencyP_def]; simp [hcnt]

private lemma ramificationIndex_eq_one_of_valDivisor_eq_zero {f : ℂ → ℂ} {a : WithTop ℂ}
    (hval : valDivisor f a = 0) : ramificationIndex a f = 1 := by
  rw [ramificationIndex_eq_deficiencyP_one]
  exact deficiencyP_eq_one_of_valDivisor_eq_zero hval 1

/-! ### Example 1.1 (`main.tex:183-185`) -/

/-- Test function `f(z) = exp(exp z)` for Example 1.1. -/
noncomputable def ex1_f (z : ℂ) : ℂ := Complex.exp (Complex.exp z)

theorem ex1_f_def : ex1_f = fun z ↦ Complex.exp (Complex.exp z) := by rfl
@[simp] theorem ex1_f_apply (z : ℂ) : ex1_f z = Complex.exp (Complex.exp z) := by rfl

private lemma differentiable_ex1_f : Differentiable ℂ ex1_f :=
  Complex.differentiable_exp.comp Complex.differentiable_exp

/-- `ex1_f` is non-constant meromorphic on `ℂ`. -/
theorem ex1_f_isNonconstantMeromorphic : IsNonconstantMeromorphic ex1_f := by
  refine (isNonconstantMeromorphic_def ex1_f).mpr
    ⟨meromorphic_of_differentiable differentiable_ex1_f, ?_⟩
  refine not_const_codiscrete_of_continuous differentiable_ex1_f.continuous
    (z₁ := 0) (z₂ := Real.pi * Complex.I) fun heq ↦ ?_
  have hnorm := congrArg norm heq
  have h1 : ‖ex1_f 0‖ = Real.exp 1 := by simp [ex1_f_apply, Complex.norm_exp]
  have h2 : ‖ex1_f (Real.pi * Complex.I)‖ = Real.exp (-1) := by
    simp [ex1_f_apply, Complex.exp_pi_mul_I, Complex.norm_exp]
  rw [h1, h2, Real.exp_eq_exp] at hnorm
  linarith

/-- `ex1_f` omits `0`, so `valDivisor ex1_f 0 = 0`. -/
theorem ex1_f_valDivisor_zero : valDivisor ex1_f 0 = 0 :=
  valDivisor_coe_eq_zero_of_ne (a₀ := 0) differentiable_ex1_f fun _ ↦ Complex.exp_ne_zero _

/-- `ex1_f` is entire, so `valDivisor ex1_f ⊤ = 0`. -/
theorem ex1_f_valDivisor_top : valDivisor ex1_f ⊤ = 0 :=
  valDivisor_top_eq_zero_of_differentiable differentiable_ex1_f

/-- `Θ(∞, ex1_f) = 1`. -/
theorem ex1_f_ramificationIndex_top : ramificationIndex ⊤ ex1_f = 1 :=
  ramificationIndex_eq_one_of_valDivisor_eq_zero ex1_f_valDivisor_top

/-- `Θ(0, ex1_f) = 1`. -/
theorem ex1_f_ramificationIndex_zero : ramificationIndex 0 ex1_f = 1 :=
  ramificationIndex_eq_one_of_valDivisor_eq_zero ex1_f_valDivisor_zero

/-- `δ_p(0, ex1_f) = 1` for every `p : ℕ`. -/
theorem ex1_f_deficiencyP_zero (p : ℕ) : deficiencyP p 0 ex1_f = 1 :=
  deficiencyP_eq_one_of_valDivisor_eq_zero ex1_f_valDivisor_zero p

private lemma deriv_ex1_f (z : ℂ) :
    (derivMonomial 1).eval ex1_f z = Complex.exp z * ex1_f z := by
  rw [derivMonomial_eval_apply, iteratedDeriv_one]
  have hd : HasDerivAt ex1_f (Complex.exp (Complex.exp z) * Complex.exp z) z :=
    (Complex.hasDerivAt_exp (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)
  rw [hd.deriv, mul_comm]; rfl

/-- **Example 1.1** (`main.tex:183-185`): `f(z) = exp(exp z)` and `M[f] = f'` share `0` and `∞`
CM (`l = ⊤`) and satisfy all three deficiency inequalities `(1.15)`–`(1.17)`, yet `f ≢ M[f]`. -/
theorem example_1_1 :
    IsNonconstantMeromorphic ex1_f ∧
      SharesWeighted ex1_f ((derivMonomial 1).eval ex1_f) 0 ⊤ ∧
      SharesWeighted ex1_f ((derivMonomial 1).eval ex1_f) ⊤ ⊤ ∧
      ((3 + ((derivMonomial 1).lambda : ℝ)) * ramificationIndex ⊤ ex1_f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 ex1_f +
          ((derivMonomial 1).degree : ℝ) * deficiencyP (2 + (derivMonomial 1).order) 0 ex1_f >
        3 + ((derivMonomial 1).weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      (((7 / 2 : ℝ) + ((derivMonomial 1).lambda : ℝ)) * ramificationIndex ⊤ ex1_f +
          (1 / 2 : ℝ) * ramificationIndex 0 ex1_f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 ex1_f +
          ((derivMonomial 1).degree : ℝ) * deficiencyP (2 + (derivMonomial 1).order) 0 ex1_f >
        4 + ((derivMonomial 1).weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      ((6 + 2 * ((derivMonomial 1).lambda : ℝ)) * ramificationIndex ⊤ ex1_f +
          2 * ramificationIndex 0 ex1_f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 ex1_f +
          ((derivMonomial 1).degree : ℝ) * deficiencyP (2 + (derivMonomial 1).order) 0 ex1_f +
          ((derivMonomial 1).degree : ℝ) * deficiencyP (1 + (derivMonomial 1).order) 0 ex1_f >
        8 + 2 * ((derivMonomial 1).weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      ¬ ex1_f =ᶠ[codiscrete ℂ] (derivMonomial 1).eval ex1_f := by
  have hMeval_eq : (derivMonomial 1).eval ex1_f = fun z ↦ Complex.exp z * ex1_f z :=
    funext deriv_ex1_f
  have hMdiff : Differentiable ℂ ((derivMonomial 1).eval ex1_f) := by
    rw [hMeval_eq]; exact Complex.differentiable_exp.mul differentiable_ex1_f
  have hM_val0 : valDivisor ((derivMonomial 1).eval ex1_f) 0 = 0 :=
    valDivisor_coe_eq_zero_of_ne (a₀ := 0) hMdiff fun z ↦ by
      rw [deriv_ex1_f]; exact mul_ne_zero (Complex.exp_ne_zero z) (Complex.exp_ne_zero _)
  have hshare0 : SharesWeighted ex1_f ((derivMonomial 1).eval ex1_f) 0 ⊤ := by
    rw [sharesWeighted_def, sharesWeightedOn_top_iff]
    intro _ _; rw [ex1_f_valDivisor_zero, hM_val0]
  have hshareTop : SharesWeighted ex1_f ((derivMonomial 1).eval ex1_f) ⊤ ⊤ := by
    rw [sharesWeighted_def, sharesWeightedOn_top_iff]
    intro _ _; rw [ex1_f_valDivisor_top, valDivisor_top_eq_zero_of_differentiable hMdiff]
  have hneq : ¬ ex1_f =ᶠ[codiscrete ℂ] (derivMonomial 1).eval ex1_f := by
    refine not_eventuallyEq_codiscrete_of_continuous differentiable_ex1_f.continuous
      hMdiff.continuous (z := 1) fun heq ↦ ?_
    rw [deriv_ex1_f] at heq
    have hmul : 1 * ex1_f 1 = Complex.exp 1 * ex1_f 1 := by simpa using heq
    have hexp1 : Complex.exp 1 = 1 :=
      (mul_right_cancel₀ (by simp [ex1_f_apply, Complex.exp_ne_zero] : ex1_f 1 ≠ 0) hmul).symm
    have hnorm := congrArg norm hexp1
    simp only [Complex.norm_exp, Complex.one_re, norm_one] at hnorm
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  have hmu : mu 1 2 = 1 := by simp [mu_def]
  have hmuStar : muStar 1 2 = 2 := by simp [muStar_def, mu_def]
  refine ⟨ex1_f_isNonconstantMeromorphic, hshare0, hshareTop, ?_, ?_, ?_, hneq⟩ <;>
    · simp only [derivMonomial_lambda, derivMonomial_degree, derivMonomial_order,
        derivMonomial_weight, hmu, hmuStar, ex1_f_ramificationIndex_top,
        ex1_f_ramificationIndex_zero, ex1_f_deficiencyP_zero]
      norm_num

/-! ### Example 1.2 (`main.tex:187-190`) -/

/-- Test function `f(z) = A * exp z + B * exp (-z)` for Example 1.2. -/
noncomputable def ex2_f (A B : ℂ) (z : ℂ) : ℂ := A * Complex.exp z + B * Complex.exp (-z)

theorem ex2_f_def (A B : ℂ) :
    ex2_f A B = fun z ↦ A * Complex.exp z + B * Complex.exp (-z) := by rfl

@[simp] theorem ex2_f_apply (A B z : ℂ) :
    ex2_f A B z = A * Complex.exp z + B * Complex.exp (-z) := by rfl

/-- Small function `a(z) = z⁻¹` for Example 1.2. -/
noncomputable def ex2_a (z : ℂ) : ℂ := z⁻¹

theorem ex2_a_def : ex2_a = fun z : ℂ ↦ z⁻¹ := by rfl
@[simp] theorem ex2_a_apply (z : ℂ) : ex2_a z = z⁻¹ := by rfl

private lemma differentiable_ex2_f (A B : ℂ) : Differentiable ℂ (ex2_f A B) := by
  rw [ex2_f_def]
  exact (Complex.differentiable_exp.const_mul A).add
    ((Complex.differentiable_exp.comp differentiable_neg).const_mul B)

private lemma ex2_h_diff (A B : ℂ) :
    Differentiable ℂ (fun z ↦ A * Complex.exp (2 * z) + B) :=
  ((Complex.differentiable_exp.comp ((differentiable_const (2 : ℂ)).mul
    differentiable_id)).const_mul A).add_const B

private lemma ex2_f_eq_exp_neg_mul_h (A B z : ℂ) :
    ex2_f A B z = Complex.exp (-z) * (A * Complex.exp (2 * z) + B) := by
  have h1 : Complex.exp (-z) * (A * Complex.exp (2 * z)) = A * Complex.exp z := by
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
  rw [ex2_f_apply, mul_add, h1, mul_comm (Complex.exp (-z)) B]

private lemma posLog_two_mul_exp (z : ℂ) :
    posLog ‖Complex.exp (2 * z)‖ = 2 * posLog ‖Complex.exp z‖ := by
  have hexp : Complex.exp (2 * z) = Complex.exp z ^ 2 := by rw [two_mul, Complex.exp_add, sq]
  rw [hexp, norm_pow, posLog_pow]; norm_num

private lemma posLog_linear_dom_bound {A : ℂ} (hA : A ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ {x w : ℂ}, ‖w‖ ≤ M → 1 ≤ ‖x‖ →
      |posLog ‖A * x + w‖ - posLog ‖x‖| ≤ C := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  refine ⟨max (posLog (‖A‖ + M)) (max (posLog (2 / ‖A‖)) (posLog (2 * M / ‖A‖))),
    fun {x w} hw hx ↦ ?_⟩
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have hup : posLog ‖A * x + w‖ ≤ posLog ‖x‖ + posLog (‖A‖ + M) := by
    have hnorm : ‖A * x + w‖ ≤ (‖A‖ + M) * ‖x‖ := by
      calc ‖A * x + w‖ ≤ ‖A‖ * ‖x‖ + ‖w‖ := by simpa [norm_mul] using norm_add_le (A * x) w
        _ ≤ ‖A‖ * ‖x‖ + M * ‖x‖ := by gcongr; exact hw.trans (le_mul_of_one_le_right hM hx)
        _ = (‖A‖ + M) * ‖x‖ := by ring
    exact (posLog_le_posLog (by linarith [norm_nonneg (A * x + w)]) hnorm).trans
      (posLog_mul.trans_eq (add_comm _ _))
  have hlo :
      posLog ‖x‖ ≤ posLog ‖A * x + w‖ + max (posLog (2 / ‖A‖)) (posLog (2 * M / ‖A‖)) := by
    by_cases hbig : 2 * M ≤ ‖A‖ * ‖x‖
    · have hnorm : (‖A‖ / 2) * ‖x‖ ≤ ‖A * x + w‖ := by
        have htri := norm_sub_norm_le (A * x) (-w)
        rw [sub_neg_eq_add, norm_neg, norm_mul] at htri
        linarith
      have hfac : ‖x‖ = (2 / ‖A‖) * ((‖A‖ / 2) * ‖x‖) := by field_simp [hA_pos.ne']
      have h1 : posLog ‖x‖ ≤ posLog (2 / ‖A‖) + posLog ((‖A‖ / 2) * ‖x‖) := by
        conv_lhs => rw [hfac]
        exact posLog_mul
      have h2 := posLog_le_posLog (by linarith [mul_nonneg hA_pos.le hx_nn]) hnorm
      linarith [le_max_left (posLog (2 / ‖A‖)) (posLog (2 * M / ‖A‖))]
    · push Not at hbig
      have h1 := posLog_le_posLog (by linarith) ((le_div_iff₀' hA_pos).mpr hbig.le)
      linarith [posLog_nonneg (x := ‖A * x + w‖),
        le_max_right (posLog (2 / ‖A‖)) (posLog (2 * M / ‖A‖))]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [le_max_right (posLog (‖A‖ + M)) (max (posLog (2 / ‖A‖)) (posLog (2 * M / ‖A‖)))]
  · linarith [le_max_left (posLog (‖A‖ + M)) (max (posLog (2 / ‖A‖)) (posLog (2 * M / ‖A‖)))]

private lemma ex2_f_pointwise_posLog_bound {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ C : ℝ, ∀ z : ℂ,
      |posLog ‖ex2_f A B z‖ - (posLog ‖Complex.exp z‖ + posLog ‖Complex.exp (-z)‖)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := posLog_linear_dom_bound hA (norm_nonneg B)
  obtain ⟨C₂, hC₂⟩ := posLog_linear_dom_bound hB (norm_nonneg A)
  refine ⟨max C₁ C₂, fun z ↦ ?_⟩
  have huv : ‖Complex.exp z‖ * ‖Complex.exp (-z)‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
  have hu_pos : 0 < ‖Complex.exp z‖ := norm_pos_iff.mpr (Complex.exp_ne_zero z)
  have hv_pos : 0 < ‖Complex.exp (-z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero (-z))
  rcases le_or_gt 1 ‖Complex.exp z‖ with hu1 | hu1
  · have hv1 : ‖Complex.exp (-z)‖ ≤ 1 := by nlinarith
    have hv0 : posLog ‖Complex.exp (-z)‖ = 0 :=
      (posLog_eq_zero_iff _).mpr (abs_le.mpr ⟨by linarith, hv1⟩)
    have hw : ‖B * Complex.exp (-z)‖ ≤ ‖B‖ := by
      simpa [norm_mul] using mul_le_of_le_one_right (norm_nonneg B) hv1
    rw [ex2_f_apply, hv0, add_zero]
    exact (hC₁ hw hu1).trans (le_max_left C₁ C₂)
  · have hv1 : 1 ≤ ‖Complex.exp (-z)‖ := by nlinarith
    have hu0 : posLog ‖Complex.exp z‖ = 0 :=
      (posLog_eq_zero_iff _).mpr (abs_le.mpr ⟨by linarith, hu1.le⟩)
    have hw : ‖A * Complex.exp z‖ ≤ ‖A‖ := by
      simpa [norm_mul] using mul_le_of_le_one_right (norm_nonneg A) hu1.le
    rw [ex2_f_apply, add_comm (A * Complex.exp z), hu0, zero_add]
    exact (hC₂ hw hv1).trans (le_max_right C₁ C₂)

private lemma ex2_h_pointwise_posLog_bound {A B : ℂ} (hA : A ≠ 0) :
    ∃ C : ℝ, ∀ z : ℂ,
      |posLog ‖A * Complex.exp (2 * z) + B‖ - 2 * posLog ‖Complex.exp z‖| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := posLog_linear_dom_bound hA (norm_nonneg B)
  refine ⟨max C₁ (posLog (‖A‖ + ‖B‖)), fun z ↦ ?_⟩
  rw [← posLog_two_mul_exp z]
  rcases le_or_gt 1 ‖Complex.exp (2 * z)‖ with hw1 | hw1
  · exact (hC₁ le_rfl hw1).trans (le_max_left _ _)
  · have hw0 : posLog ‖Complex.exp (2 * z)‖ = 0 :=
      (posLog_eq_zero_iff _).mpr (abs_le.mpr ⟨by linarith [norm_nonneg (Complex.exp (2 * z))],
        hw1.le⟩)
    have hnorm : ‖A * Complex.exp (2 * z) + B‖ ≤ ‖A‖ + ‖B‖ :=
      (norm_add_le _ B).trans (by
        rw [norm_mul]; gcongr; exact mul_le_of_le_one_right (norm_nonneg A) hw1.le)
    rw [hw0, sub_zero, abs_of_nonneg posLog_nonneg]
    exact (posLog_le_posLog (by linarith [norm_nonneg (A * Complex.exp (2 * z) + B)]) hnorm).trans
      (le_max_right _ _)

private lemma circleIntegrable_posLog_norm_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (r : ℝ) : CircleIntegrable (fun z ↦ posLog ‖f z‖) 0 r :=
  (meromorphic_of_differentiable hf).meromorphicOn.circleIntegrable_posLog_norm

private lemma circleAverage_abs_sub_le {f g : ℂ → ℝ} {c : ℂ} {r C : ℝ}
    (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r)
    (hC : ∀ z : ℂ, |f z - g z| ≤ C) :
    |circleAverage f c r - circleAverage g c r| ≤ C := by
  rw [← Real.circleAverage_sub hf hg]
  exact Real.abs_circleAverage_le_circleAverage_abs.trans
    (Real.circleAverage_mono_on_of_le_circle (hf.sub hg).abs fun z _ ↦ hC z)

private lemma circleAverage_posLog_exp_neg (r : ℝ) :
    circleAverage (fun z ↦ posLog ‖Complex.exp (-z)‖) 0 r =
      circleAverage (fun z ↦ posLog ‖Complex.exp z‖) 0 r := by
  rw [← Real.circleAverage_neg_radius]
  simp only [Real.circleAverage_def, circleMap, zero_add, Complex.ofReal_neg, neg_mul, neg_neg]

private lemma ex2_f_characteristic_sub_two_mul_exp_bounded {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ C : ℝ, ∀ r : ℝ,
      |characteristic (ex2_f A B) ⊤ r - 2 * characteristic Complex.exp ⊤ r| ≤ C := by
  obtain ⟨C, hC⟩ := ex2_f_pointwise_posLog_bound hA hB
  refine ⟨C, fun r ↦ ?_⟩
  rw [characteristic_top_eq_proximity_of_differentiable (differentiable_ex2_f A B) r,
    characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r,
    proximity_top, proximity_top]
  have hci_f := circleIntegrable_posLog_norm_of_diff (differentiable_ex2_f A B) r
  have hci_e1 := circleIntegrable_posLog_norm_of_diff Complex.differentiable_exp r
  have hci_e2 : CircleIntegrable (fun z ↦ posLog ‖Complex.exp (-z)‖) 0 r :=
    circleIntegrable_posLog_norm_of_diff (Complex.differentiable_exp.comp differentiable_neg) r
  have havg : circleAverage (fun z ↦ posLog ‖Complex.exp z‖ + posLog ‖Complex.exp (-z)‖) 0 r =
      2 * circleAverage (fun z ↦ posLog ‖Complex.exp z‖) 0 r := by
    rw [Real.circleAverage_fun_add hci_e1 hci_e2, circleAverage_posLog_exp_neg]; ring
  rw [← havg]
  exact circleAverage_abs_sub_le hci_f (hci_e1.fun_add hci_e2) hC

private lemma ex2_h_characteristic_sub_two_mul_exp_bounded {A B : ℂ} (hA : A ≠ 0) :
    ∃ C : ℝ, ∀ r : ℝ,
      |characteristic (fun z ↦ A * Complex.exp (2 * z) + B) ⊤ r -
        2 * characteristic Complex.exp ⊤ r| ≤ C := by
  obtain ⟨C, hC⟩ := ex2_h_pointwise_posLog_bound (B := B) hA
  refine ⟨C, fun r ↦ ?_⟩
  rw [characteristic_top_eq_proximity_of_differentiable (ex2_h_diff A B) r,
    characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r,
    proximity_top, proximity_top]
  have hci_h := circleIntegrable_posLog_norm_of_diff (ex2_h_diff A B) r
  have hci_e := circleIntegrable_posLog_norm_of_diff Complex.differentiable_exp r
  have havg : circleAverage (fun z ↦ 2 * posLog ‖Complex.exp z‖) 0 r =
      2 * circleAverage (fun z ↦ posLog ‖Complex.exp z‖) 0 r := by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := (2 : ℝ))
      (f := fun z ↦ posLog ‖Complex.exp z‖) (c := 0) (R := r)
  rw [← havg]
  exact circleAverage_abs_sub_le hci_h (hci_e.const_mul 2) hC

private lemma ex2_f_isTranscendental {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    IsTranscendental (ex2_f A B) := by
  obtain ⟨C, hC⟩ := ex2_f_characteristic_sub_two_mul_exp_bounded hA hB
  have hge : ∀ᶠ r in atTop,
      characteristic Complex.exp ⊤ r ≤ characteristic (ex2_f A B) ⊤ r := by
    filter_upwards [isTranscendental_exp.tendsto_characteristic_top_atTop.eventually_ge_atTop
      (max C 1)] with r hr
    have h1 := (abs_le.mp (hC r)).1
    have hrC : C ≤ characteristic Complex.exp ⊤ r := (le_max_left C 1).trans hr
    linarith
  have hpos : ∀ᶠ r in atTop, 0 < characteristic (ex2_f A B) ⊤ r :=
    (hge.and isTranscendental_exp.2.1).mono fun _ ⟨hle, hpe⟩ ↦ hpe.trans_le hle
  have hlim : Tendsto (fun r ↦ Real.log r / characteristic (ex2_f A B) ⊤ r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r ↦ Real.log r / characteristic Complex.exp ⊤ r) ?_
      isTranscendental_exp.2.2
    filter_upwards [eventually_ge_atTop (1 : ℝ), hge, isTranscendental_exp.2.1]
      with r hr1 hle hpe
    rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg hr1) (hpe.trans_le hle).le)]
    exact div_le_div_of_nonneg_left (Real.log_nonneg hr1) hpe hle
  exact (isTranscendental_def (ex2_f A B)).mpr
    ⟨meromorphic_of_differentiable (differentiable_ex2_f A B), hpos, hlim⟩

/-- `ex2_f A B` is non-constant meromorphic whenever `A ≠ 0` and `B ≠ 0`. -/
theorem ex2_f_isNonconstantMeromorphic {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    IsNonconstantMeromorphic (ex2_f A B) :=
  IsTranscendental.isNonconstantMeromorphic (ex2_f_isTranscendental hA hB)

private lemma ex2_a_ne_codiscrete_zero : ¬ ex2_a =ᶠ[codiscrete ℂ] 0 := by
  intro h0
  have h1 : ex2_a 1 = 0 := tendsto_nhds_unique
    (((continuousAt_inv₀ one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 1)) tendsto_const_nhds
  simp [ex2_a_apply] at h1

/-- `ex2_a(z) = z⁻¹` is a small function with respect to `ex2_f A B` (`A, B ≠ 0`). -/
theorem ex2_a_isSmallFunction {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    IsSmallFunction (ex2_f A B) ex2_a := by
  refine (isSmallFunction_def _ _).mpr ⟨Meromorphic.id.inv, ?_⟩
  have heq_rat : ex2_a =ᶠ[codiscrete ℂ] evalRatFunc (RatFunc.X)⁻¹ :=
    (evalRatFunc_inv_eventuallyEq (RatFunc.X)).symm.mono fun _ hz ↦ by simpa [ex2_a_apply] using hz
  have hOlog : characteristic ex2_a ⊤ =O[atTop] Real.log := by
    refine (isBigO_characteristic_evalRatFunc_log (RatFunc.X)⁻¹).congr' ?_ EventuallyEq.rfl
    exact (eventually_ge_atTop (1 : ℝ)).mono fun _ hr1 ↦
      (characteristic_congr_codiscrete heq_rat (by linarith)).symm
  exact isFiniteMeasureSmallError_of_isBigO_log_of_isTranscendental
    (ex2_f_isTranscendental hA hB) hOlog

/-- `Θ(∞, ex2_f A B) = 1`. -/
theorem ex2_f_ramificationIndex_top {A B : ℂ} (_hA : A ≠ 0) (_hB : B ≠ 0) :
    ramificationIndex ⊤ (ex2_f A B) = 1 :=
  ramificationIndex_eq_one_of_valDivisor_eq_zero
    (valDivisor_top_eq_zero_of_differentiable (differentiable_ex2_f A B))

/-- `Θ(0, ex2_f A B) = 0` for `A, B ≠ 0`. -/
theorem ex2_f_ramificationIndex_zero {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ramificationIndex 0 (ex2_f A B) = 0 := by
  let h : ℂ → ℂ := fun z ↦ A * Complex.exp (2 * z) + B
  have hh_diff := ex2_h_diff A B
  have hh_nc : IsNonconstantMeromorphic h := by
    refine (isNonconstantMeromorphic_def h).mpr ⟨meromorphic_of_differentiable hh_diff, ?_⟩
    refine not_const_codiscrete_of_continuous hh_diff.continuous
      (z₁ := 0) (z₂ := Real.pi * Complex.I / 2) fun heq ↦ ?_
    have hmul : (2 : ℂ) * (↑Real.pi * Complex.I / 2) = ↑Real.pi * Complex.I := by ring
    have h01 : A + B = -A + B := by simpa [h, hmul, Complex.exp_pi_mul_I] using heq
    have h2A : (2 : ℂ) * A = 0 := by linear_combination h01
    exact hA ((mul_eq_zero.mp h2A).resolve_left two_ne_zero)
  have hval_h_top : valDivisor h ⊤ = 0 := valDivisor_top_eq_zero_of_differentiable hh_diff
  have hval_h_B : valDivisor h (B : WithTop ℂ) = 0 :=
    valDivisor_coe_eq_zero_of_ne hh_diff fun z hz ↦
      mul_ne_zero hA (Complex.exp_ne_zero _) (by linear_combination hz)
  have hval_f_eq_h : valDivisor (ex2_f A B) 0 = valDivisor h 0 := by
    have hfac : ex2_f A B = (fun z : ℂ ↦ Complex.exp (-z)) * h :=
      funext (ex2_f_eq_exp_neg_mul_h A B)
    rw [valDivisor_zero, valDivisor_zero]
    ext z
    simp only [Function.locallyFinsuppWithin.posPart_apply]
    have hexp_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-w)) z :=
      (Complex.differentiable_exp.comp differentiable_neg).analyticAt z
    rw [divisor_apply (meromorphic_of_differentiable (differentiable_ex2_f A B)).meromorphicOn
        (mem_univ z),
      divisor_apply (meromorphic_of_differentiable hh_diff).meromorphicOn (mem_univ z), hfac,
      meromorphicOrderAt_mul_of_ne_zero hexp_an (Complex.exp_ne_zero _)]
  have hN_f_eq_h : ∀ r : ℝ, truncatedLogCounting (ex2_f A B) 0 r = truncatedLogCounting h 0 r :=
    fun r ↦ by
      rw [← truncatedLogCounting_valDivisor, ← truncatedLogCounting_valDivisor, hval_f_eq_h]
  obtain ⟨R, hR_small, hR_smt⟩ :=
    secondMainTheorem_truncated_isFiniteMeasureSmallError hh_nc ({0, B} : Finset ℂ)
  obtain ⟨Cf, hCf⟩ := ex2_f_characteristic_sub_two_mul_exp_bounded hA hB
  obtain ⟨Ch, hCh⟩ := ex2_h_characteristic_sub_two_mul_exp_bounded (B := B) hA
  have hdiff_char : ∀ r : ℝ, |characteristic (ex2_f A B) ⊤ r - characteristic h ⊤ r| ≤ Cf + Ch :=
    fun r ↦ by
      have h1 := abs_le.mp (hCf r); have h2 := abs_le.mp (hCh r)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  let R' : ℝ → ℝ := fun r ↦ R r + (Cf + Ch)
  have hf_nc := ex2_f_isNonconstantMeromorphic hA hB
  have hR'_small : IsFiniteMeasureSmallError (ex2_f A B) R' := by
    refine (hR_small.of_characteristic_le two_pos
      ⟨∅, MeasurableSet.empty, empty_subset _, by simp, ?_⟩).add
      (IsFiniteMeasureSmallError.of_const hf_nc (Cf + Ch))
    filter_upwards [hf_nc.tendsto_characteristic_top_atTop.eventually_ge_atTop (Cf + Ch)]
      with r hr _
    linarith [(abs_le.mp (hdiff_char r)).1]
  have hbound_f : ∀ᶠ r in atTop,
      characteristic (ex2_f A B) ⊤ r ≤ truncatedLogCounting (ex2_f A B) 0 r + R' r := by
    filter_upwards [hR_smt] with r hsmt
    have hcard : (({0, B} : Finset ℂ).card : ℝ) - 1 = 1 := by
      rw [Finset.card_pair hB.symm]; norm_num
    rw [hcard, one_mul, Finset.sum_pair hB.symm, WithTop.coe_zero,
      truncatedLogCounting_eq_zero_of_valDivisor_eq_zero hval_h_top,
      truncatedLogCounting_eq_zero_of_valDivisor_eq_zero hval_h_B,
      zero_add, add_zero, ← hN_f_eq_h r] at hsmt
    dsimp only [R']; linarith [(abs_le.mp (hdiff_char r)).2]
  have hlimsup_ge : 1 ≤ limsup (fun r ↦
      pTruncatedLogCounting (ex2_f A B) 0 1 r / characteristic (ex2_f A B) ⊤ r) atTop := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨E, _, _, hEt, hbd⟩ := (isFiniteMeasureSmallError_def _ _).mp hR'_small
    have hfreq : ∃ᶠ r in atTop, (1 - ε / 2 : ℝ) ≤
        pTruncatedLogCounting (ex2_f A B) 0 1 r / characteristic (ex2_f A B) ⊤ r := by
      refine ((hasZeroUpperDensity_of_measure_ne_top hEt.ne).frequently_notMem.and_eventually
        (hf_nc.eventually_characteristic_top_pos.and
          (hbound_f.and (hbd (ε / 2) (half_pos hε))))).mono ?_
      rintro r ⟨hrE, hT_pos, hfb, hRb⟩
      have hR_le : R' r ≤ (ε / 2) * characteristic (ex2_f A B) ⊤ r := (abs_le.mp (hRb hrE)).2
      rw [pTruncatedLogCounting_one, le_div_iff₀ hT_pos]; linarith
    linarith [Filter.le_limsup_of_frequently_le hfreq
      (pTruncatedLogCounting_div_characteristic_bounded hf_nc 0 1).1]
  have hlimsup_le := (pTruncatedLogCounting_div_characteristic_bounded hf_nc 0 1).2.2.2
  rw [ramificationIndex_eq_deficiencyP_one, deficiencyP_def]; linarith

/-- `δ_p(0, ex2_f A B) = 0` for all `p ≥ 1` and `A, B ≠ 0`. -/
theorem ex2_f_deficiencyP_zero {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    deficiencyP p 0 (ex2_f A B) = 0 := by
  have hf_nc := ex2_f_isNonconstantMeromorphic hA hB
  have h0 := deficiencyP_nonneg hf_nc 0 p
  have h1 := deficiencyP_anti_mono_p hf_nc 0 hp
  rw [← ramificationIndex_eq_deficiencyP_one, ex2_f_ramificationIndex_zero hA hB] at h1
  linarith

/-- `(derivMonomial 2).eval (ex2_f A B) = ex2_f A B` everywhere on `ℂ`. -/
theorem derivMonomial_two_eval_ex2_f (A B : ℂ) :
    (derivMonomial 2).eval (ex2_f A B) = ex2_f A B := by
  rw [derivMonomial_eval_def, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (ex2_f A B) = fun z ↦ A * Complex.exp z - B * Complex.exp (-z) := by
    ext z
    have hd : HasDerivAt (ex2_f A B) (A * Complex.exp z + B * (Complex.exp (-z) * -1)) z :=
      ((Complex.hasDerivAt_exp z).const_mul A).add
        (((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).const_mul B)
    exact hd.deriv.trans (by ring)
  rw [hd1]
  ext z
  have hd2 : HasDerivAt (fun w ↦ A * Complex.exp w - B * Complex.exp (-w))
      (A * Complex.exp z - B * (Complex.exp (-z) * -1)) z :=
    ((Complex.hasDerivAt_exp z).const_mul A).sub
      (((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).const_mul B)
  exact hd2.deriv.trans (by rw [ex2_f_apply]; ring)

/-- **Example 1.2** (`main.tex:187-190`): for `A, B ≠ 0`, `f(z) = A e^z + B e^{-z}` and
`M[f] = f''` share `a(z) = z⁻¹` CM and satisfy `M[f] = f`, yet all three deficiency
inequalities `(1.15)`–`(1.17)` fail strictly. -/
theorem example_1_2 {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    IsNonconstantMeromorphic (ex2_f A B) ∧
      IsSmallFunction (ex2_f A B) ex2_a ∧
      ¬ ex2_a =ᶠ[codiscrete ℂ] 0 ∧
      SharesSmallFunWeighted (ex2_f A B) ((derivMonomial 2).eval (ex2_f A B)) ex2_a ⊤ ∧
      ((3 + ((derivMonomial 2).lambda : ℝ)) * ramificationIndex ⊤ (ex2_f A B) +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 (ex2_f A B) +
          ((derivMonomial 2).degree : ℝ) *
            deficiencyP (2 + (derivMonomial 2).order) 0 (ex2_f A B) <
        3 + ((derivMonomial 2).weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      (((7 / 2 : ℝ) + ((derivMonomial 2).lambda : ℝ)) * ramificationIndex ⊤ (ex2_f A B) +
          (1 / 2 : ℝ) * ramificationIndex 0 (ex2_f A B) +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 (ex2_f A B) +
          ((derivMonomial 2).degree : ℝ) *
            deficiencyP (2 + (derivMonomial 2).order) 0 (ex2_f A B) <
        4 + ((derivMonomial 2).weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      ((6 + 2 * ((derivMonomial 2).lambda : ℝ)) * ramificationIndex ⊤ (ex2_f A B) +
          2 * ramificationIndex 0 (ex2_f A B) +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 (ex2_f A B) +
          ((derivMonomial 2).degree : ℝ) *
            deficiencyP (2 + (derivMonomial 2).order) 0 (ex2_f A B) +
          ((derivMonomial 2).degree : ℝ) *
            deficiencyP (1 + (derivMonomial 2).order) 0 (ex2_f A B) <
        8 + 2 * ((derivMonomial 2).weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      (derivMonomial 2).eval (ex2_f A B) = ex2_f A B := by
  have hMeq := derivMonomial_two_eval_ex2_f A B
  have hshare :
      SharesSmallFunWeighted (ex2_f A B) ((derivMonomial 2).eval (ex2_f A B)) ex2_a ⊤ := by
    rw [hMeq, sharesSmallFunWeighted_def, sharesWeighted_def, sharesWeightedOn_top_iff]
    intro _ _; rfl
  have hmu : mu 1 2 = 1 := by simp [mu_def]
  have hmuStar : muStar 1 2 = 2 := by simp [muStar_def, mu_def]
  have htop := ex2_f_ramificationIndex_top hA hB
  have hzero := ex2_f_ramificationIndex_zero hA hB
  have hd2 := ex2_f_deficiencyP_zero hA hB (by norm_num : 1 ≤ 2)
  have hd3 := ex2_f_deficiencyP_zero hA hB (by norm_num : 1 ≤ 3)
  have hd4 := ex2_f_deficiencyP_zero hA hB (by norm_num : 1 ≤ 4)
  refine ⟨ex2_f_isNonconstantMeromorphic hA hB, ex2_a_isSmallFunction hA hB,
    ex2_a_ne_codiscrete_zero, hshare, ?_, ?_, ?_, hMeq⟩ <;>
    · simp only [derivMonomial_lambda, derivMonomial_degree, derivMonomial_order,
        derivMonomial_weight, hmu, hmuStar, htop, hzero, hd2, hd3, hd4]
      norm_num

/-! ### Example 1.3 (`main.tex:192-194`) -/

private def ex3_mon0 : DiffMonomial where
  order := 0
  exp i := if i = 0 then 2 else 0
  exp_eq_zero_of_lt {_i} hi := ite_eq_right hi.ne'

private def ex3_mon1 : DiffMonomial where
  order := 0
  exp i := if i = 0 then 1 else 0
  exp_eq_zero_of_lt {_i} hi := ite_eq_right hi.ne'

/-- Explicit differential polynomial `P[f] = f^2 + 2 * f` for Example 1.3. -/
def ex3_P : DiffPolynomial where
  t := 2
  coeff j _ := if j = 0 then 1 else 2
  monomial j := if j = 0 then ex3_mon0 else ex3_mon1

theorem ex3_P_eval_def (f : ℂ → ℂ) :
    ex3_P.eval f = fun z ↦ f z ^ 2 + 2 * f z := by
  ext z
  rw [DiffPolynomial.eval_apply]
  change ∑ j : Fin 2, (if j = 0 then (1 : ℂ) else 2) *
      (if j = 0 then ex3_mon0 else ex3_mon1).eval f z = _
  rw [Fin.sum_univ_two]
  simp [DiffMonomial.eval_apply, ex3_mon0, ex3_mon1, iteratedDeriv_zero]

theorem ex3_P_eval_apply (f : ℂ → ℂ) (z : ℂ) :
    ex3_P.eval f z = f z ^ 2 + 2 * f z := by rw [ex3_P_eval_def]

/-- Test function `f(z) = exp z` for Example 1.3. -/
noncomputable def ex3_f (z : ℂ) : ℂ := Complex.exp z

theorem ex3_f_def : ex3_f = Complex.exp := by rfl
@[simp] theorem ex3_f_apply (z : ℂ) : ex3_f z = Complex.exp z := by rfl

/-- Differential monomial `M[f] = f'''` for Example 1.3. -/
def ex3_M : DiffMonomial := derivMonomial 3

theorem ex3_M_def : ex3_M = derivMonomial 3 := by rfl

/-- `ex3_f` is non-constant meromorphic on `ℂ`. -/
theorem ex3_f_isNonconstantMeromorphic : IsNonconstantMeromorphic ex3_f := by
  rw [ex3_f_def]; exact IsTranscendental.isNonconstantMeromorphic isTranscendental_exp

/-- `valDivisor ex3_f 0 = 0`. -/
theorem ex3_f_valDivisor_zero : valDivisor ex3_f 0 = 0 :=
  valDivisor_coe_eq_zero_of_ne (a₀ := 0) Complex.differentiable_exp fun _ ↦ Complex.exp_ne_zero _

/-- `valDivisor ex3_f ⊤ = 0`. -/
theorem ex3_f_valDivisor_top : valDivisor ex3_f ⊤ = 0 :=
  valDivisor_top_eq_zero_of_differentiable Complex.differentiable_exp

/-- `Θ(∞, ex3_f) = 1`. -/
theorem ex3_f_ramificationIndex_top : ramificationIndex ⊤ ex3_f = 1 :=
  ramificationIndex_eq_one_of_valDivisor_eq_zero ex3_f_valDivisor_top

/-- `Θ(0, ex3_f) = 1`. -/
theorem ex3_f_ramificationIndex_zero : ramificationIndex 0 ex3_f = 1 :=
  ramificationIndex_eq_one_of_valDivisor_eq_zero ex3_f_valDivisor_zero

/-- `δ_p(0, ex3_f) = 1` for every `p : ℕ`. -/
theorem ex3_f_deficiencyP_zero (p : ℕ) : deficiencyP p 0 ex3_f = 1 :=
  deficiencyP_eq_one_of_valDivisor_eq_zero ex3_f_valDivisor_zero p

private lemma iteratedDeriv_three_exp : ex3_M.eval ex3_f = ex3_f := by
  rw [ex3_M_def, ex3_f_def, derivMonomial_eval_def, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, Complex.deriv_exp, Complex.deriv_exp, Complex.deriv_exp]

/-- **Example 1.3** (`main.tex:192-194`): `f(z) = exp z`, `P[f] = f^2 + 2 f`, and `M[f] = f'''`
satisfy `P[f] + 1 = (M[f] + 1)^2` so `P[f]` and `M[f]` share `(-1, 0)` (and `(1.17)` holds for
`n = 1` and `n = 2`), yet `P[f] ≢ M[f]`. -/
theorem example_1_3 :
    IsNonconstantMeromorphic ex3_f ∧
      SharesWeighted (ex3_P.eval ex3_f) (ex3_M.eval ex3_f) ((-1 : ℂ) : WithTop ℂ) 0 ∧
      (ramificationIndex ⊤ ex3_f = 1 ∧ ramificationIndex 0 ex3_f = 1 ∧
        ∀ p : ℕ, deficiencyP p 0 ex3_f = 1) ∧
      ((6 + 2 * (ex3_M.lambda : ℝ)) * ramificationIndex ⊤ ex3_f +
          2 * ramificationIndex 0 ex3_f +
          (mu 1 2 : ℝ) * deficiencyP (muStar 1 2) 0 ex3_f +
          (ex3_M.degree : ℝ) * deficiencyP (2 + ex3_M.order) 0 ex3_f +
          (ex3_M.degree : ℝ) * deficiencyP (1 + ex3_M.order) 0 ex3_f >
        8 + 2 * (ex3_M.weight : ℝ) + (mu 1 2 : ℝ) - (1 : ℝ)) ∧
      ((6 + 2 * (ex3_M.lambda : ℝ)) * ramificationIndex ⊤ ex3_f +
          2 * ramificationIndex 0 ex3_f +
          (mu 2 2 : ℝ) * deficiencyP (muStar 2 2) 0 ex3_f +
          (ex3_M.degree : ℝ) * deficiencyP (2 + ex3_M.order) 0 ex3_f +
          (ex3_M.degree : ℝ) * deficiencyP (1 + ex3_M.order) 0 ex3_f >
        8 + 2 * (ex3_M.weight : ℝ) + (mu 2 2 : ℝ) - (2 : ℝ)) ∧
      ¬ ex3_P.eval ex3_f =ᶠ[codiscrete ℂ] ex3_M.eval ex3_f := by
  have hM_eq : ex3_M.eval ex3_f = ex3_f := iteratedDeriv_three_exp
  have hshare :
      SharesWeighted (ex3_P.eval ex3_f) (ex3_M.eval ex3_f) ((-1 : ℂ) : WithTop ℂ) 0 := by
    rw [sharesWeighted_def, sharesWeightedOn_zero_iff]
    intro z _
    let g : ℂ → ℂ := fun w ↦ ex3_f w + 1
    have hg_diff : Differentiable ℂ g := Complex.differentiable_exp.add_const 1
    have hg_m := meromorphic_of_differentiable hg_diff
    have hPsub : (fun w ↦ ex3_P.eval ex3_f w - (-1 : ℂ)) = g ^ 2 := by
      ext w; simp only [ex3_P_eval_apply, Pi.pow_apply, g]; ring
    have hMsub : (fun w ↦ ex3_M.eval ex3_f w - (-1 : ℂ)) = g := by
      ext w; simp only [hM_eq, g, sub_neg_eq_add]
    rw [valDivisor_coe, valDivisor_coe, hPsub, hMsub,
      Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.posPart_apply,
      divisor_pow hg_m.meromorphicOn 2, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
      nsmul_eq_mul, posPart_def, posPart_def]
    have hnn : 0 ≤ divisor g univ z := by
      rw [divisor_apply hg_m.meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr (hg_diff.analyticAt z).meromorphicOrderAt_nonneg
    omega
  have hP_diff : Differentiable ℂ (ex3_P.eval ex3_f) := by
    rw [ex3_P_eval_def]
    exact (Complex.differentiable_exp.pow 2).add (Complex.differentiable_exp.const_mul 2)
  have hM_diff : Differentiable ℂ (ex3_M.eval ex3_f) := by
    rw [hM_eq]; exact Complex.differentiable_exp
  have hneq : ¬ ex3_P.eval ex3_f =ᶠ[codiscrete ℂ] ex3_M.eval ex3_f := by
    refine not_eventuallyEq_codiscrete_of_continuous hP_diff.continuous hM_diff.continuous
      (z := 0) ?_
    rw [hM_eq]; simp only [ex3_P_eval_apply, ex3_f_apply, Complex.exp_zero]; norm_num
  have hmu1 : mu 1 2 = 1 := by simp [mu_def]
  have hmuStar1 : muStar 1 2 = 2 := by simp [muStar_def, mu_def]
  have hmu2 : mu 2 2 = 2 := by simp [mu_def]
  have hmuStar2 : muStar 2 2 = 1 := by simp [muStar_def, mu_def]
  refine ⟨ex3_f_isNonconstantMeromorphic, hshare,
    ⟨ex3_f_ramificationIndex_top, ex3_f_ramificationIndex_zero, ex3_f_deficiencyP_zero⟩,
    ?_, ?_, hneq⟩ <;>
    · simp only [ex3_M_def, derivMonomial_lambda, derivMonomial_degree, derivMonomial_order,
        derivMonomial_weight, hmu1, hmuStar1, hmu2, hmuStar2, ex3_f_ramificationIndex_top,
        ex3_f_ramificationIndex_zero, ex3_f_deficiencyP_zero]
      norm_num

end Papers.arxiv_1608_02228
