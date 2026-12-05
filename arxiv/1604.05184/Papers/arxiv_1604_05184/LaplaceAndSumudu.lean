module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon Atangana, "Derivative with two
   fractional orders: New door of investigation toward revolution in fractional calculus",
   arXiv:1604.05184, https://arxiv.org/abs/1604.05184. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1604_05184.BoundednessAndBridge
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.LaplaceTransform.Quadrant.GreenIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Laplace and Sumudu Transforms, Prabhakar Specialization, and Series Divergence

Formalizes the integral-transform theory of Section 3 of `arXiv:1604.05184`
(`main.tex`), establishing the Sumudu transform API and exact
Laplace–Sumudu inversion bridge, Fubini convolution theorems for the bi-order kernel, true
Laplace and Sumudu transforms of `biOrderRL` ($AR$) and `biOrderCaputo` ($AC$), the valid
Prabhakar Laplace specialization when the Mittag-Leffler time exponent equals $\beta$, and
rigorous counterexamples for every faulty series, Wright-function, and transform formula in
Section 3.

## Main declarations

- `Papers.«arxiv-1604.05184».sumuduTransform`, `Papers.«arxiv-1604.05184».sumuduTransform_def`,
  `Papers.«arxiv-1604.05184».sumuduTransform_eq_inv_mul_realLaplaceTransform`,
  `Papers.«arxiv-1604.05184».realLaplaceTransform_eq_inv_mul_sumuduTransform`: Sumudu transform,
  elementary evaluations, and exact Laplace–Sumudu equivalence for $u > 0$.
- `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderKernelBase_pos`,
  `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderKernelBase_le`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderKernelBase_pos`,
  `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderKernelBase_conv`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderKernelBase_conv`: kernel positivity, power-law
  Laplace upper bound, and Fubini convolution theorems.
- `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderRL`,
  `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderRL_of_deriv`,
  `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderCaputo`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderRL`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderRL_of_deriv`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderCaputo`: true Laplace and Sumudu transform
  formulas for `biOrderRL` and `biOrderCaputo`, with exact evaluations on constants and `id`.
- `Papers.«arxiv-1604.05184».realLaplaceTransform_prabhakar_eq_gamma_case`,
  `Papers.«arxiv-1604.05184».realLaplaceTransform_mittagLeffler_kernel_single_order`: valid
  Prabhakar Laplace identity and single-order Atangana–Baleanu specialization ($t^\beta$ argument).
- `Papers.«arxiv-1604.05184».wrightTerm`, `Papers.«arxiv-1604.05184».paperWrightTerm`,
  `Papers.«arxiv-1604.05184».not_summable_gamma_ratio_mul_pow`,
  `Papers.«arxiv-1604.05184».not_summable_wrightTerm`,
  `Papers.«arxiv-1604.05184».not_summable_paperLaplaceWright_eq242`,
  `Papers.«arxiv-1604.05184».not_summable_paperLaplaceWright_eq264`,
  `Papers.«arxiv-1604.05184».not_summable_paperSumudu_eq469`,
  `Papers.«arxiv-1604.05184».not_summable_sumuduSeries_correctedGamma`: Stirling divergence
  counterexamples for the Wright and Sumudu series of Section 3.
- `Papers.«arxiv-1604.05184».realLaplaceTransform_biOrderRL_one_ne_two`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderRL_one_ne_two`,
  `Papers.«arxiv-1604.05184».sumuduTransform_biOrderCaputo_const_ne_biOrderRL`,
  `Papers.«arxiv-1604.05184».not_sumuduTransform_biOrderRL_eq_paper_eq428`,
  `Papers.«arxiv-1604.05184».exists_nat_Gamma_mul_add_one_ne`,
  `Papers.«arxiv-1604.05184».paperSumudu_eq469_term_two_ne_corrected`: counterexamples for missing
  transform factors, heading/operator mismatch, spurious $u^{-1}$ factor, and Gamma-argument
  substitution.

## Source correspondence

In `main.tex` (Section 3):
- Laplace transform of $AR$ (lines 200–221, eqs. (6)–(7)):
  `realLaplaceTransform_biOrderKernelBase_conv`, `realLaplaceTransform_biOrderRL`,
  `realLaplaceTransform_biOrderRL_of_deriv`.
- Prabhakar Laplace formula (lines 222–237, eq. (8)):
  `realLaplaceTransform_prabhakar_eq_gamma_case`,
  `realLaplaceTransform_mittagLeffler_kernel_single_order`.
- Wright series expressions (lines 239–273, eqs. (9)–(11)): `wrightTerm`, `paperWrightDenom`,
  `paperWrightTerm`, `paperWrightDenom_zero`, `wrightTerm_ne_paperWrightTerm`,
  `summable_paperWrightTerm`, `not_summable_wrightTerm`, `not_summable_paperLaplaceWright_eq242`,
  `not_summable_paperLaplaceWright_eq264`, `realLaplaceTransform_biOrderRL_one_ne_two`.
- Theorem 2 Laplace step (lines 369–403, eq. (20)): `realLaplaceTransform_biOrderCaputo`,
  `realLaplaceTransform_biOrderCaputo_eq_RL_sub`.
- Sumudu transform of $AC$ / $AR$ (lines 414–481, eqs. (22)–(27)): `sumuduTransform`,
  `sumuduTransform_eq_inv_mul_realLaplaceTransform`, `sumuduTransform_biOrderKernelBase_conv`,
  `sumuduTransform_biOrderRL`, `sumuduTransform_biOrderRL_of_deriv`,
  `sumuduTransform_biOrderCaputo`, `sumuduTransform_biOrderCaputo_const_ne_biOrderRL`,
  `not_sumuduTransform_biOrderRL_eq_paper_eq428`, `exists_nat_Gamma_mul_add_one_ne`,
  `paperSumudu_eq469_term_two_ne_corrected`, `not_summable_paperSumudu_eq469`,
  `not_summable_sumuduSeries_correctedGamma`, `sumuduTransform_biOrderRL_one_ne_two`.

## Formalization notes

- Eq. (10) (lines 255–259) writes $r(a_j + A_j r)$ and $r(b_j + B_j r)$ in place of
  $\Gamma(a_j + A_j r)$ and $\Gamma(b_j + B_j r)$, causing the $r = 0$ denominator to vanish
  (`paperWrightDenom_zero`), changing term values (`wrightTerm_ne_paperWrightTerm`), and making
  the series artificially converge (`summable_paperWrightTerm`).
- Eqs. (9), (11), and (20) (lines 242–250, 263–272, and 383–402) apply a formal ${}_2\Psi_1$
  series with upper rate $\alpha + \beta$ exceeding lower rate $\beta$, which diverges for all
  $\alpha, \beta \in (0, 1)$ and $s > 0$ (`not_summable_paperLaplaceWright_eq242`,
  `not_summable_paperLaplaceWright_eq264`), and eq. (11) (lines 261–273) omits $F(p)$
  (`realLaplaceTransform_biOrderRL_one_ne_two`).
- Lines 414–418 announce $S(AC)$ while eq. (22) (line 418) computes $S(AR)$
  (`sumuduTransform_biOrderCaputo_const_ne_biOrderRL`); eq. (22) (line 428) omits the factor $u$
  from Sumudu convolution (`sumuduTransform_biOrderKernelBase_conv`,
  `not_sumuduTransform_biOrderRL_eq_paper_eq428`); eqs. (24)–(27) (lines 446–480) replace
  $\Gamma(\beta j + 1)$ by $\Gamma(\alpha j + 1)$ (`exists_nat_Gamma_mul_add_one_ne`,
  `paperSumudu_eq469_term_two_ne_corrected`), interchange integral and sum into a series that
  diverges for all $\alpha, \beta \in (0, 1)$ and $u > 0$ even after correcting the Gamma index
  (`not_summable_paperSumudu_eq469`, `not_summable_sumuduSeries_correctedGamma`), and omit $S(f)$
  in eq. (27) (lines 475–481) (`sumuduTransform_biOrderRL_one_ne_two`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_1604_05184

/-! ### Sumudu Transform API and Laplace–Sumudu Inversion Bridge -/

/-- Unilateral Sumudu transform $\mathcal{S}\{f\}(u) =
\int_{(0, \infty)} \mathrm{e}^{-t} f(u t)\,\mathrm{d}t$ for $f : \mathbb{R} \to \mathbb{R}$ and
$u \in \mathbb{R}$. -/
noncomputable def sumuduTransform (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * f (u * t)

/-- Definitional unfolding of `sumuduTransform`. -/
lemma sumuduTransform_def (f : ℝ → ℝ) (u : ℝ) :
    sumuduTransform f u = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * f (u * t) := rfl

/-- The Sumudu transform of the zero function vanishes. -/
@[simp, grind =]
theorem sumuduTransform_zero (u : ℝ) : sumuduTransform 0 u = 0 := by
  simp [sumuduTransform_def]

/-- The Sumudu transform of a constant function is the same constant:
$\mathcal{S}\{c\}(u) = c$. -/
@[simp]
theorem sumuduTransform_const (c u : ℝ) : sumuduTransform (fun _ ↦ c) u = c := by
  rw [sumuduTransform_def, integral_mul_const]
  have hexp : (∫ t in Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
    have hg := Real.Gamma_eq_integral zero_lt_one
    rw [Real.Gamma_one] at hg
    simpa [sub_self, Real.rpow_zero, mul_one] using hg.symm
  rw [hexp, one_mul]

/-- The Sumudu transform preserves constant scalar multiplication. -/
theorem sumuduTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    sumuduTransform (fun t ↦ c * f t) u = c * sumuduTransform f u := by
  rw [sumuduTransform_def, sumuduTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- Additivity of the Sumudu transform for Sumudu-integrable functions. -/
theorem sumuduTransform_add {f g : ℝ → ℝ} {u : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * g (u * t)) (Ioi 0)) :
    sumuduTransform (f + g) u = sumuduTransform f u + sumuduTransform g u := by
  rw [sumuduTransform_def, sumuduTransform_def, sumuduTransform_def, ← integral_add hf hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [mul_add]

/-- The Sumudu transform of the identity function is $\mathcal{S}\{\mathrm{id}\}(u) = u$. -/
@[simp]
theorem sumuduTransform_id (u : ℝ) : sumuduTransform id u = u := by
  rw [sumuduTransform_def]
  have heq : (fun t : ℝ ↦ Real.exp (-t) * id (u * t)) =
      fun t : ℝ ↦ u * (Real.exp (-t) * t ^ ((2 : ℝ) - 1)) := by
    ext t
    simp only [id_eq, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    ring
  have hg := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)
  rw [Real.Gamma_two] at hg
  rw [heq, integral_const_mul, ← hg, mul_one]

/-- Integrability equivalence between the Sumudu transform at $u > 0$ and the real Laplace
transform at $u^{-1}$. -/
theorem integrableOn_sumuduTransform_iff {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) (Ioi 0) ↔
      IntegrableOn (fun s : ℝ ↦ Real.exp (-u⁻¹ * s) * f s) (Ioi 0) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-u⁻¹ * s) * f s
  have heq : (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) = fun t : ℝ ↦ g (u * t) := by
    ext t
    dsimp only [g]
    rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
  rw [heq]
  simpa only [mul_zero] using integrableOn_Ioi_comp_mul_left_iff g 0 hu

/-- Exact Sumudu-to-Laplace bridge for $u > 0$:
$\mathcal{S}\{f\}(u) = u^{-1} \mathcal{L}_{\mathbb{R}}\{f\}(u^{-1})$. -/
theorem sumuduTransform_eq_inv_mul_realLaplaceTransform (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    sumuduTransform f u = u⁻¹ * LaplaceTransform.realLaplaceTransform f u⁻¹ := by
  rw [sumuduTransform_def, LaplaceTransform.realLaplaceTransform_def]
  let g : ℝ → ℝ := fun s ↦ Real.exp (-u⁻¹ * s) * f s
  have heq : (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) = fun t : ℝ ↦ g (u * t) := by
    ext t
    dsimp only [g]
    rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
  rw [heq, integral_comp_mul_left_Ioi g 0 hu, mul_zero, smul_eq_mul]

/-- Exact Laplace-to-Sumudu bridge for $p > 0$:
$\mathcal{L}_{\mathbb{R}}\{f\}(p) = p^{-1} \mathcal{S}\{f\}(p^{-1})$. -/
theorem realLaplaceTransform_eq_inv_mul_sumuduTransform (f : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform f p = p⁻¹ * sumuduTransform f p⁻¹ := by
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform f (inv_pos.mpr hp), inv_inv, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul]

/-! ### Kernel Laplace/Sumudu Bounds and Fubini Convolution Theorems -/

private lemma integrableOn_exp_neg_mul_const_Ioi {p : ℝ} (hp : 0 < p) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * c) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t)) (Ioi 0) := by
    have hscale := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ Real.exp (-s)) 0 hp).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent zero_lt_one)
    refine hscale.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    rw [neg_mul]
  exact h1.mul_const c

private lemma integrableOn_exp_neg_mul_id_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * t) (Ioi 0) := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (p * t) ^ ((2 : ℝ) - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ ((2 : ℝ) - 1)) 0
      hp).mpr (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul p⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  linear_combination (Real.exp (-p * t) * t) * inv_mul_cancel₀ hp.ne'

private lemma realLaplaceTransform_const {c p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (fun _ ↦ c) p = c * p⁻¹ := by
  rw [realLaplaceTransform_eq_inv_mul_sumuduTransform _ hp, sumuduTransform_const]
  ring

private lemma realLaplaceTransform_id {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform id p = p⁻¹ ^ 2 := by
  rw [realLaplaceTransform_eq_inv_mul_sumuduTransform _ hp, sumuduTransform_id, sq]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {α p : ℝ} (hα1 : α < 1) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ ((1 - α) - 1) * Real.exp (-(p * t))) (Ioi 0) := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (p * t) ^ (1 - α - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 - α - 1)) 0 hp).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (p ^ (-(1 - α - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have hs_c : p ^ (-(1 - α - 1)) * p ^ (1 - α - 1) = 1 := by
    rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hp.le (mem_Ioi.mp ht).le, neg_mul]
  linear_combination t ^ (1 - α - 1) * Real.exp (-(p * t)) * hs_c

/-- Strict positivity of $\mathcal{L}_{\mathbb{R}}\{k_{\alpha, \beta}\}(p)$ for
$\alpha < 1$, $0 < \beta < 1$, and $p > 0$. -/
theorem realLaplaceTransform_biOrderKernelBase_pos {α β p : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    0 < LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p := by
  rw [LaplaceTransform.realLaplaceTransform_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hvol : 0 < volume (Ioi (0 : ℝ)) := by simp [Real.volume_Ioi]
    refine hvol.trans_le (measure_mono fun t ht ↦ ⟨?_, ht⟩)
    exact (mul_pos (Real.exp_pos _) (biOrderKernelBase_pos hβ0 hβ1 (mem_Ioi.mp ht))).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (biOrderKernelBase_nonneg hβ0 hβ1 (mem_Ioi.mp ht).le)
  · exact integrableOn_exp_neg_mul_biOrderKernelBase_Ioi hα1 hβ0 hβ1 hp

/-- Power-law upper bound $\mathcal{L}_{\mathbb{R}}\{k_{\alpha, \beta}\}(p) \le
\Gamma(1 - \alpha) p^{\alpha - 1}$ for $\alpha < 1$, $0 < \beta < 1$, and $p > 0$. -/
theorem realLaplaceTransform_biOrderKernelBase_le {α β p : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p ≤
      Real.Gamma (1 - α) * p ^ (α - 1) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hk := integrableOn_exp_neg_mul_biOrderKernelBase_Ioi (α := α) (β := β) hα1 hβ0 hβ1 hp
  have hr := integrableOn_rpow_mul_exp_neg_mul_Ioi hα1 hp
  have hmono : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * biOrderKernelBase α β t) ≤
      ∫ t in Ioi (0 : ℝ), t ^ ((1 - α) - 1) * Real.exp (-(p * t)) := by
    refine setIntegral_mono_on hk hr measurableSet_Ioi fun t ht ↦ ?_
    rw [show (1 - α) - 1 = -α by ring, neg_mul, mul_comm (t ^ (-α))]
    exact mul_le_mul_of_nonneg_left (biOrderKernelBase_le_rpow hβ0 hβ1 (mem_Ioi.mp ht).le)
      (Real.exp_pos _).le
  refine hmono.trans_eq ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hα1) hp, one_div,
    Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_sub, mul_comm]

/-- Strict positivity of $\mathcal{S}\{k_{\alpha, \beta}\}(u)$ for $\alpha < 1$,
$0 < \beta < 1$, and $u > 0$. -/
theorem sumuduTransform_biOrderKernelBase_pos {α β u : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u) :
    0 < sumuduTransform (biOrderKernelBase α β) u := by
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu]
  exact mul_pos (inv_pos.mpr hu)
    (realLaplaceTransform_biOrderKernelBase_pos hα1 hβ0 hβ1 (inv_pos.mpr hu))

private noncomputable def kernelLaplaceProd (α β p : ℝ) (f : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  {q : ℝ × ℝ | q.2 < q.1}.indicator fun q ↦
    Real.exp (-p * q.1) * (biOrderKernelBase α β (q.1 - q.2) * f q.2)

private lemma indicator_Ioi_comp_sub_real (g : ℝ → ℝ) (τ : ℝ) :
    (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator g (t + -τ)) = (Ioi τ).indicator (fun t ↦ g (t - τ)) := by
  ext t
  by_cases h : τ < t
  · rw [indicator_of_mem (mem_Ioi.mpr (by linarith : 0 < t + -τ)),
      indicator_of_mem (mem_Ioi.mpr h), sub_eq_add_neg]
  · rw [indicator_of_notMem (fun hm ↦ h (by linarith [mem_Ioi.mp hm])), indicator_of_notMem h]

private lemma integral_Ioi_indicator_comp_sub_mul_real (g : ℝ → ℝ) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∫ t in Ioi (0 : ℝ), (Ioi τ).indicator (fun x ↦ g (x - τ) * c) t) =
      (∫ v in Ioi (0 : ℝ), g v) * c := by
  rw [integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hτ.le), integral_mul_const,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← indicator_Ioi_comp_sub_real, integral_add_right_eq_self]

private lemma kernelLaplaceProd_slice_u (α β p : ℝ) (f : ℝ → ℝ) (τ t : ℝ) :
    kernelLaplaceProd α β p f (t, τ) = (Ioi τ).indicator (fun x ↦
      (Real.exp (-p * (x - τ)) * biOrderKernelBase α β (x - τ)) *
        (Real.exp (-p * τ) * f τ)) t := by
  dsimp only [kernelLaplaceProd]
  by_cases h : τ < t
  · rw [indicator_of_mem (show (t, τ) ∈ {q : ℝ × ℝ | q.2 < q.1} from h),
      indicator_of_mem (mem_Ioi.mpr h),
      show -p * t = -p * (t - τ) + -p * τ by ring, Real.exp_add]
    ring
  · rw [indicator_of_notMem (show (t, τ) ∉ {q : ℝ × ℝ | q.2 < q.1} from h),
      indicator_of_notMem (show t ∉ Ioi τ from h)]

private lemma integral_kernelLaplaceProd_left (α β p : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (∫ τ in Ioi (0 : ℝ), kernelLaplaceProd α β p f (t, τ)) =
      Real.exp (-p * t) * ∫ τ in Ioo 0 t, f τ * biOrderKernelBase α β (t - τ) := by
  by_cases ht : 0 < t
  · have hsub : Ioo (0 : ℝ) t ⊆ Ioi (0 : ℝ) := fun _ hu ↦ hu.1
    rw [← integral_const_mul, ← Measure.restrict_restrict_of_subset hsub,
      ← integral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    dsimp only [kernelLaplaceProd]
    by_cases h : τ < t
    · simp only [mem_ofPred_eq, h, indicator_of_mem, mem_Ioo, mem_Ioi.mp hτ, and_self]
      ring
    · simp [h, mem_Ioo]
  · push Not at ht
    rw [Ioo_eq_empty_of_le ht, setIntegral_empty, mul_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have hnot : ¬ τ < t := fun hlt ↦ (mem_Ioi.mp hτ).not_ge (hlt.le.trans ht)
    simp [kernelLaplaceProd, hnot]

private lemma integrable_kernelLaplaceProd {α β p : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * f τ) (Ioi 0)) :
    Integrable (kernelLaplaceProd α β p f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let e : ℝ → ℝ := fun t ↦ Real.exp (-p * t)
  let g₁ : ℝ → ℝ := fun v ↦ e v * biOrderKernelBase α β v
  have hg₁ : Integrable g₁ ν := integrableOn_exp_neg_mul_biOrderKernelBase_Ioi hα1 hβ0 hβ1 hp
  have hf_meas : AEStronglyMeasurable f ν :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (p * τ)).aestronglyMeasurable.mul
      hf.1).congr
      (Eventually.of_forall fun τ ↦ by
        rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
          one_mul])
  have hH_meas : AEStronglyMeasurable (kernelLaplaceProd α β p f) (ν.prod ν) := by
    rw [show kernelLaplaceProd α β p f = fun q : ℝ × ℝ ↦ e q.1 *
        ((S.indicator fun q' : ℝ × ℝ ↦ biOrderKernelBase α β (q'.1 - q'.2)) q * f q.2) by
      ext q
      by_cases hq : q ∈ S <;> simp [kernelLaplaceProd, S, e, hq]]
    exact ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ e q.1).aestronglyMeasurable).mul
      (((aestronglyMeasurable_indicator_iff hS).mpr (((continuousOn_biOrderKernelBase_Ioi hβ0).comp
        (continuous_fst.sub continuous_snd).continuousOn
        fun _ hq ↦ sub_pos.mpr hq).aestronglyMeasurable hS)).mul hf_meas.comp_snd)
  rw [integrable_prod_iff' hH_meas]
  refine ⟨?_, (hf.norm.const_mul (∫ v, ‖g₁ v‖ ∂ν)).mono'
      hH_meas.norm.prod_swap.integral_prod_right' ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have h1 := ((integrable_indicator_iff measurableSet_Ioi).mpr hg₁).comp_add_right (-τ)
    rw [indicator_Ioi_comp_sub_real, integrable_indicator_iff measurableSet_Ioi] at h1
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (mem_Ioi.mp hτ).le)]
      exact h1.mul_const (e τ * f τ))).congr
      (Eventually.of_forall fun t ↦ (kernelLaplaceProd_slice_u α β p f τ t).symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact le_of_eq (by
      dsimp only [ν]
      rw [integral_congr_ae (g := (Ioi τ).indicator fun x ↦ ‖g₁ (x - τ)‖ * ‖e τ * f τ‖)
          (Eventually.of_forall fun t ↦ by
            rw [kernelLaplaceProd_slice_u, norm_indicator_eq_indicator_norm]
            simp [g₁, e]),
        integral_Ioi_indicator_comp_sub_mul_real (fun v ↦ ‖g₁ v‖) ‖e τ * f τ‖ hτ])

/-- Exponentially damped half-line integrability of the bi-order kernel convolution
$t \mapsto \int_0^t f(\tau) k_{\alpha, \beta}(t - \tau)\,\mathrm{d}\tau$ for $\alpha < 1$,
$\beta \in (0, 1)$, and $p > 0$ whenever $\tau \mapsto \mathrm{e}^{-p \tau} f(\tau)$ is integrable
on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_biOrderKernelBase_conv {α β p : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * f τ) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) *
      ∫ τ in Ioo 0 t, f τ * biOrderKernelBase α β (t - τ)) (Ioi 0) :=
  (integrable_kernelLaplaceProd hα1 hβ0 hβ1 hp hf).integral_prod_left.congr
    (Eventually.of_forall (integral_kernelLaplaceProd_left α β p f))

/-- Laplace convolution identity for `biOrderKernelBase`: for $\alpha < 1$, $\beta \in (0, 1)$,
and $p > 0$, whenever $\tau \mapsto \mathrm{e}^{-p \tau} f(\tau)$ is integrable on $(0, \infty)$,
$\mathcal{L}_{\mathbb{R}}\{f * k_{\alpha, \beta}\}(p) =
\mathcal{L}_{\mathbb{R}}\{k_{\alpha, \beta}\}(p) \cdot \mathcal{L}_{\mathbb{R}}\{f\}(p)$. -/
theorem realLaplaceTransform_biOrderKernelBase_conv {α β p : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * f τ) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ ∫ τ in Ioo 0 t, f τ * biOrderKernelBase α β (t - τ)) p =
      LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p *
        LaplaceTransform.realLaplaceTransform f p := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H := kernelLaplaceProd α β p f
  have hH : Integrable H (ν.prod ν) := integrable_kernelLaplaceProd hα1 hβ0 hβ1 hp hf
  rw [LaplaceTransform.realLaplaceTransform_def,
    show (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) *
        ∫ τ in Ioo 0 t, f τ * biOrderKernelBase α β (t - τ)) = ∫ t, ∫ τ, H (t, τ) ∂ν ∂ν from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        (integral_kernelLaplaceProd_left α β p f t).symm,
    ← integral_prod H hH, integral_prod_symm H hH,
    show (∫ τ, ∫ t, H (t, τ) ∂ν ∂ν) = ∫ τ in Ioi (0 : ℝ),
        (∫ v in Ioi (0 : ℝ), Real.exp (-p * v) * biOrderKernelBase α β v) *
          (Real.exp (-p * τ) * f τ) from
      setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
        dsimp only [ν]
        rw [integral_congr_ae (Eventually.of_forall (kernelLaplaceProd_slice_u α β p f τ)),
          integral_Ioi_indicator_comp_sub_mul_real
            (fun v ↦ Real.exp (-p * v) * biOrderKernelBase α β v)
            (Real.exp (-p * τ) * f τ) hτ],
    integral_const_mul, ← LaplaceTransform.realLaplaceTransform_def,
    ← LaplaceTransform.realLaplaceTransform_def]

/-- Sumudu convolution identity for `biOrderKernelBase`: for $\alpha < 1$, $\beta \in (0, 1)$,
and $u > 0$, whenever $t \mapsto \mathrm{e}^{-t} f(u t)$ is integrable on $(0, \infty)$,
$\mathcal{S}\{f * k_{\alpha, \beta}\}(u) =
u \cdot \mathcal{S}\{k_{\alpha, \beta}\}(u) \cdot \mathcal{S}\{f\}(u)$. -/
theorem sumuduTransform_biOrderKernelBase_conv {α β u : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u)
    (hf : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) (Ioi 0)) :
    sumuduTransform (fun t : ℝ ↦ ∫ τ in Ioo 0 t, f τ * biOrderKernelBase α β (t - τ)) u =
      u * sumuduTransform (biOrderKernelBase α β) u * sumuduTransform f u := by
  have hf_lap : IntegrableOn (fun τ : ℝ ↦ Real.exp (-u⁻¹ * τ) * f τ) (Ioi 0) :=
    (integrableOn_sumuduTransform_iff hu).mp hf
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    realLaplaceTransform_biOrderKernelBase_conv hα1 hβ0 hβ1 (inv_pos.mpr hu) hf_lap,
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu),
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu), inv_inv]
  field_simp [hu.ne']

/-! ### True Laplace and Sumudu Transforms of `biOrderRL` and `biOrderCaputo` -/

private lemma continuousWithinAt_conv_zero {α β p : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf_lap : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * f τ) (Ioi 0))
    (hf_bdd : ∃ δ > 0, ∃ M : ℝ, ∀ τ ∈ Ioo 0 δ, |f τ| ≤ M) :
    ContinuousWithinAt (fun y : ℝ ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ))
      (Ici 0) 0 := by
  obtain ⟨δ, hδ, M, hM⟩ := hf_bdd
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (p * τ)).aestronglyMeasurable.mul
      hf_lap.1).congr
      (Eventually.of_forall fun τ ↦ by
        rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
          one_mul])
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ y : ℝ in 𝓝[Ici 0] 0,
      ‖(∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ)) -
          ∫ τ in Ioo 0 (0 : ℝ), f τ * biOrderKernelBase α β ((0 : ℝ) - τ)‖ ≤
        M₀ * (y ^ (1 - α) / (1 - α)) := by
    have hmem : Ici (0 : ℝ) ∩ Iio δ ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
    filter_upwards [hmem] with y hy
    rw [Ioo_self, setIntegral_empty, sub_zero, Real.norm_eq_abs]
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp [Real.zero_rpow (sub_pos.mpr hα1).ne']
    · have hk := integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := 0) (x := y)
        hα1 hβ0 hβ1
      have hsub_δ : Ioo 0 y ⊆ Ioo 0 δ := Ioo_subset_Ioo le_rfl hy.2.le
      have hint : IntegrableOn (fun τ : ℝ ↦ f τ * biOrderKernelBase α β (y - τ)) (Ioo 0 y) := by
        refine (hk.const_mul M₀).mono' ?_ ?_
        · exact (hf_meas.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).mul
            (((continuousOn_biOrderKernelBase_Ioi hβ0).comp
              (continuousOn_const.sub continuousOn_id)
              fun τ (hτ : τ ∈ Ioo 0 y) ↦ sub_pos.mpr hτ.2).aestronglyMeasurable
              measurableSet_Ioo)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hk_nn := biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr hτ.2).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
          exact mul_le_mul_of_nonneg_right ((hM τ (hsub_δ hτ)).trans (le_max_left M 0)) hk_nn
      calc |∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ)|
          ≤ ∫ τ in Ioo 0 y, ‖f τ * biOrderKernelBase α β (y - τ)‖ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun τ ↦ f τ * biOrderKernelBase α β (y - τ)) (μ := volume.restrict (Ioo 0 y))
        _ ≤ ∫ τ in Ioo 0 y, M₀ * biOrderKernelBase α β (y - τ) := by
            refine setIntegral_mono_on hint.norm (hk.const_mul M₀) measurableSet_Ioo fun τ hτ ↦ ?_
            have hk_nn := biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr hτ.2).le
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
            exact mul_le_mul_of_nonneg_right ((hM τ (hsub_δ hτ)).trans (le_max_left M 0)) hk_nn
        _ = M₀ * ∫ τ in Ioo 0 y, biOrderKernelBase α β (y - τ) := integral_const_mul _ _
        _ = M₀ * ∫ u in Ioo 0 y, biOrderKernelBase α β u := by
            congr 1
            rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hy0.le, ← intervalIntegral.integral_of_le hy0.le]
            have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
              (biOrderKernelBase α β) y
            simpa only [sub_self, sub_zero] using hsub
        _ ≤ M₀ * (y ^ (1 - α) / (1 - α)) :=
            mul_le_mul_of_nonneg_left (integral_Ioo_biOrderKernelBase_le hα1 hβ0 hβ1 hy0.le) hM₀
  have htend : Tendsto (fun y : ℝ ↦ M₀ * (y ^ (1 - α) / (1 - α))) (𝓝[Ici 0] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ ↦ M₀ * (y ^ (1 - α) / (1 - α))) :=
      continuous_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hα1).le).div_const
        (1 - α))
    simpa [Real.zero_rpow (sub_pos.mpr hα1).ne'] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound htend

/-- Laplace transform of the Riemann–Liouville-type bi-order derivative for $\alpha < 1$,
$\beta \in (0, 1)$, and $p > 0$ under local boundedness near $0^+$ and Laplace-integrability of
$f$ and the convolution derivative:
$\mathcal{L}_{\mathbb{R}}\{{}_0^{AR} D_t^{\alpha, \beta} f\}(p) =
\frac{A(\beta)}{(1 - \beta)\Gamma(1 - \alpha)} p\,
\mathcal{L}_{\mathbb{R}}\{k_{\alpha, \beta}\}(p)\,\mathcal{L}_{\mathbb{R}}\{f\}(p)$. -/
theorem realLaplaceTransform_biOrderRL (A : ℝ → ℝ) {α β p : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf_lap : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * f τ) (Ioi 0))
    (hf_bdd : ∃ δ > 0, ∃ M : ℝ, ∀ τ ∈ Ioo 0 δ, |f τ| ≤ M)
    (hψ_diff : DifferentiableOn ℝ (fun y : ℝ ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ))
      (Ioi 0))
    (hψ'_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) *
      deriv (fun y : ℝ ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ)) t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (biOrderRL A α β 0 f) p =
      biOrderPrefactor A α β * p *
        LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p *
          LaplaceTransform.realLaplaceTransform f p := by
  let ψ : ℝ → ℝ := fun y ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ)
  have hcont : ContinuousWithinAt ψ (Ici 0) 0 :=
    continuousWithinAt_conv_zero hα1 hβ0 hβ1 hf_lap hf_bdd
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (deriv ψ t) t := fun t ht ↦
    (hψ_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  have hψ_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(p * t)) • ψ t) (Ioi 0) := by
    simpa only [smul_eq_mul, neg_mul] using
      integrableOn_exp_neg_mul_biOrderKernelBase_conv hα1 hβ0 hβ1 hp hf_lap
  have hψ'_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(p * t)) • deriv ψ t) (Ioi 0) := by
    simpa only [smul_eq_mul, neg_mul] using hψ'_lap
  have hibp := integral_exp_neg_mul_deriv_Ioi hcont hderiv hψ_int hψ'_int
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0, sub_zero] at hibp
  have hibp' : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * deriv ψ t) =
      p * LaplaceTransform.realLaplaceTransform ψ p := by
    simpa only [smul_eq_mul, neg_mul, LaplaceTransform.realLaplaceTransform_def] using hibp
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * biOrderRL A α β 0 f t) =
      biOrderPrefactor A α β * ∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * deriv ψ t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [biOrderRL_def]
    dsimp only [ψ]
    ring
  rw [hcongr, hibp',
    show LaplaceTransform.realLaplaceTransform ψ p =
        LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p *
          LaplaceTransform.realLaplaceTransform f p from
      realLaplaceTransform_biOrderKernelBase_conv hα1 hβ0 hβ1 hp hf_lap]
  ring

/-- Laplace transform of `biOrderRL` for $\alpha, \beta \in (0, 1)$, $p > 0$, and $C^1$ functions
on $[0, \infty)$ whose values and derivatives are Laplace-integrable at $p$; discharges the
convolution differentiability and integrability hypotheses via
`hasDerivAt_integral_biOrderKernelBase`. -/
theorem realLaplaceTransform_biOrderRL_of_deriv (A : ℝ → ℝ) {α β p : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_deriv : ContinuousOn (deriv f) (Ici 0))
    (hf_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hf'_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * deriv f t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (biOrderRL A α β 0 f) p =
      biOrderPrefactor A α β * p *
        LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p *
          LaplaceTransform.realLaplaceTransform f p := by
  let ψ : ℝ → ℝ := fun y ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ)
  have hf_bdd : ∃ δ > 0, ∃ M : ℝ, ∀ τ ∈ Ioo 0 δ, |f τ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
    exact ⟨1, zero_lt_one, M, fun τ hτ ↦ hM τ (Ioo_subset_Icc_self hτ)⟩
  have hderiv_pt : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ
      ((∫ τ in Ioo 0 t, deriv f τ * biOrderKernelBase α β (t - τ)) +
        f 0 * biOrderKernelBase α β t) t := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hd := hasDerivAt_integral_biOrderKernelBase hα0 hα1 hβ0 hβ1
      (a := 0) (X := t + 1) ⟨ht0, lt_add_one t⟩
      (hf_cont.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ hf_diff τ hτ.1)
      (hf_deriv.mono Icc_subset_Ici_self)
    simpa only [sub_zero] using hd
  have hψ_diff : DifferentiableOn ℝ ψ (Ioi 0) :=
    fun t ht ↦ (hderiv_pt t ht).differentiableAt.differentiableWithinAt
  have hψ'_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * deriv ψ t) (Ioi 0) := by
    have h1 := integrableOn_exp_neg_mul_biOrderKernelBase_conv hα1 hβ0 hβ1 hp hf'_lap
    have h2 := (integrableOn_exp_neg_mul_biOrderKernelBase_Ioi hα1 hβ0 hβ1 hp).const_mul (f 0)
    refine (h1.add h2).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.add_apply]
    rw [(hderiv_pt t ht).deriv]
    ring
  exact realLaplaceTransform_biOrderRL A hα1 hβ0 hβ1 hp hf_lap hf_bdd hψ_diff hψ'_lap

/-- Laplace transform of the Caputo-type bi-order derivative for $\alpha < 1$,
$\beta \in (0, 1)$, $p > 0$, and $f$ right-continuous at $0$ and differentiable on $(0, \infty)$
with Laplace-integrable $f$ and $f'$ at $p$:
$\mathcal{L}_{\mathbb{R}}\{{}_0^{AC} D_t^{\alpha, \beta} f\}(p) =
\frac{A(\beta)}{(1 - \beta)\Gamma(1 - \alpha)}
\mathcal{L}_{\mathbb{R}}\{k_{\alpha, \beta}\}(p)\,
\bigl(p\,\mathcal{L}_{\mathbb{R}}\{f\}(p) - f(0)\bigr)$. -/
theorem realLaplaceTransform_biOrderCaputo (A : ℝ → ℝ) {α β p : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hf'_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * deriv f t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (biOrderCaputo A α β 0 f) p =
      biOrderPrefactor A α β *
        LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p *
          (p * LaplaceTransform.realLaplaceTransform f p - f 0) := by
  have hibp := integral_exp_neg_mul_deriv_Ioi hf_cont
    (fun t ht ↦ (hf_diff t ht).hasDerivAt)
    (by simpa only [smul_eq_mul, neg_mul] using hf_lap)
    (by simpa only [smul_eq_mul, neg_mul] using hf'_lap)
  have hderiv_lap : LaplaceTransform.realLaplaceTransform (deriv f) p =
      p * LaplaceTransform.realLaplaceTransform f p - f 0 := by
    simpa only [smul_eq_mul, neg_mul, LaplaceTransform.realLaplaceTransform_def] using hibp
  have hconv := realLaplaceTransform_biOrderKernelBase_conv hα1 hβ0 hβ1 hp hf'_lap
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hmul : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * biOrderCaputo A α β 0 f t) =
      biOrderPrefactor A α β * LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ ∫ τ in Ioo 0 t, deriv f τ * biOrderKernelBase α β (t - τ)) p := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [biOrderCaputo_def]
    ring
  rw [hmul, hconv, hderiv_lap, mul_assoc]

/-- Laplace-domain $AC$–$AR$ bridge relating `biOrderCaputo` and `biOrderRL` for
$\alpha, \beta \in (0, 1)$, $p > 0$, and $C^1$ functions on $[0, \infty)$ with
Laplace-integrable values and derivatives at $p$. -/
theorem realLaplaceTransform_biOrderCaputo_eq_RL_sub (A : ℝ → ℝ) {α β p : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p)
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_deriv : ContinuousOn (deriv f) (Ici 0))
    (hf_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f t) (Ioi 0))
    (hf'_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * deriv f t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (biOrderCaputo A α β 0 f) p =
      LaplaceTransform.realLaplaceTransform (biOrderRL A α β 0 f) p -
        f 0 * (biOrderPrefactor A α β *
          LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p) := by
  rw [realLaplaceTransform_biOrderCaputo A hα1 hβ0 hβ1 hp
      (hf_cont.continuousWithinAt self_mem_Ici) hf_diff hf_lap hf'_lap,
    realLaplaceTransform_biOrderRL_of_deriv A hα0 hα1 hβ0 hβ1 hp
      hf_cont hf_diff hf_deriv hf_lap hf'_lap]
  ring

/-- Sumudu transform of the Riemann–Liouville-type bi-order derivative for $\alpha < 1$,
$\beta \in (0, 1)$, and $u > 0$ under local boundedness near $0^+$ and integrability at $u$:
$\mathcal{S}\{{}_0^{AR} D_t^{\alpha, \beta} f\}(u) =
\frac{A(\beta)}{(1 - \beta)\Gamma(1 - \alpha)}
\mathcal{S}\{k_{\alpha, \beta}\}(u)\,\mathcal{S}\{f\}(u)$. -/
theorem sumuduTransform_biOrderRL (A : ℝ → ℝ) {α β u : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u)
    (hf_sum : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) (Ioi 0))
    (hf_bdd : ∃ δ > 0, ∃ M : ℝ, ∀ τ ∈ Ioo 0 δ, |f τ| ≤ M)
    (hψ_diff : DifferentiableOn ℝ (fun y : ℝ ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ))
      (Ioi 0))
    (hψ'_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-u⁻¹ * t) *
      deriv (fun y : ℝ ↦ ∫ τ in Ioo 0 y, f τ * biOrderKernelBase α β (y - τ)) t) (Ioi 0)) :
    sumuduTransform (biOrderRL A α β 0 f) u =
      biOrderPrefactor A α β * sumuduTransform (biOrderKernelBase α β) u *
        sumuduTransform f u := by
  have hf_lap : IntegrableOn (fun τ : ℝ ↦ Real.exp (-u⁻¹ * τ) * f τ) (Ioi 0) :=
    (integrableOn_sumuduTransform_iff hu).mp hf_sum
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    realLaplaceTransform_biOrderRL A hα1 hβ0 hβ1 (inv_pos.mpr hu) hf_lap hf_bdd hψ_diff hψ'_lap,
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu),
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu), inv_inv]
  field_simp [hu.ne']

/-- Sumudu transform of `biOrderRL` for $\alpha, \beta \in (0, 1)$, $u > 0$, and $C^1$ functions
on $[0, \infty)$ with Sumudu-integrable $f$ and $f'$ at $u$. -/
theorem sumuduTransform_biOrderRL_of_deriv (A : ℝ → ℝ) {α β u : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u)
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_deriv : ContinuousOn (deriv f) (Ici 0))
    (hf_sum : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) (Ioi 0))
    (hf'_sum : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * deriv f (u * t)) (Ioi 0)) :
    sumuduTransform (biOrderRL A α β 0 f) u =
      biOrderPrefactor A α β * sumuduTransform (biOrderKernelBase α β) u *
        sumuduTransform f u := by
  have hf_lap := (integrableOn_sumuduTransform_iff hu).mp hf_sum
  have hf'_lap := (integrableOn_sumuduTransform_iff hu).mp hf'_sum
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    realLaplaceTransform_biOrderRL_of_deriv A hα0 hα1 hβ0 hβ1 (inv_pos.mpr hu)
      hf_cont hf_diff hf_deriv hf_lap hf'_lap,
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu),
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu), inv_inv]
  field_simp [hu.ne']

/-- Sumudu transform of the Caputo-type bi-order derivative for $\alpha < 1$, $\beta \in (0, 1)$,
$u > 0$, and $f$ right-continuous at $0$ and differentiable on $(0, \infty)$ with Sumudu-integrable
$f$ and $f'$ at $u$:
$\mathcal{S}\{{}_0^{AC} D_t^{\alpha, \beta} f\}(u) =
\frac{A(\beta)}{(1 - \beta)\Gamma(1 - \alpha)}
\mathcal{S}\{k_{\alpha, \beta}\}(u)\,\bigl(\mathcal{S}\{f\}(u) - f(0)\bigr)$. -/
theorem sumuduTransform_biOrderCaputo (A : ℝ → ℝ) {α β u : ℝ} {f : ℝ → ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hf_diff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_sum : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * f (u * t)) (Ioi 0))
    (hf'_sum : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * deriv f (u * t)) (Ioi 0)) :
    sumuduTransform (biOrderCaputo A α β 0 f) u =
      biOrderPrefactor A α β * sumuduTransform (biOrderKernelBase α β) u *
        (sumuduTransform f u - f 0) := by
  have hf_lap := (integrableOn_sumuduTransform_iff hu).mp hf_sum
  have hf'_lap := (integrableOn_sumuduTransform_iff hu).mp hf'_sum
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    realLaplaceTransform_biOrderCaputo A hα1 hβ0 hβ1 (inv_pos.mpr hu)
      hf_cont hf_diff hf_lap hf'_lap,
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu),
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu), inv_inv]
  field_simp [hu.ne']

/-- Laplace evaluation of `biOrderRL` on a constant function $f(t) = c$ for
$\alpha, \beta \in (0, 1)$ and $p > 0$. -/
theorem realLaplaceTransform_biOrderRL_const (A : ℝ → ℝ) {α β p : ℝ} (c : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (biOrderRL A α β 0 (fun _ ↦ c)) p =
      biOrderPrefactor A α β * c *
        LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p := by
  have hderiv0 : deriv (fun _ : ℝ ↦ c) = 0 := by ext t; exact deriv_const t c
  rw [realLaplaceTransform_biOrderRL_of_deriv A hα0 hα1 hβ0 hβ1 hp continuousOn_const
      (fun t _ ↦ differentiableAt_const c) (by rw [hderiv0]; exact continuousOn_const)
      (integrableOn_exp_neg_mul_const_Ioi hp c)
      (by rw [hderiv0]; simp only [Pi.zero_apply, mul_zero]; exact integrableOn_zero),
    realLaplaceTransform_const hp]
  field_simp [hp.ne']

/-- Sumudu evaluation of `biOrderRL` on a constant function $f(t) = c$ for
$\alpha, \beta \in (0, 1)$ and $u > 0$. -/
theorem sumuduTransform_biOrderRL_const (A : ℝ → ℝ) {α β u : ℝ} (c : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u) :
    sumuduTransform (biOrderRL A α β 0 (fun _ ↦ c)) u =
      biOrderPrefactor A α β * c * sumuduTransform (biOrderKernelBase α β) u := by
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    realLaplaceTransform_biOrderRL_const A c hα0 hα1 hβ0 hβ1 (inv_pos.mpr hu),
    realLaplaceTransform_eq_inv_mul_sumuduTransform _ (inv_pos.mpr hu), inv_inv]
  field_simp [hu.ne']

/-- Laplace evaluation of `biOrderCaputo` on the identity function $f(t) = t$ for $\alpha < 1$,
$\beta \in (0, 1)$, and $p > 0$. -/
theorem realLaplaceTransform_biOrderCaputo_id (A : ℝ → ℝ) {α β p : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (biOrderCaputo A α β 0 id) p =
      biOrderPrefactor A α β *
        LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p * p⁻¹ := by
  have hderiv1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext t; simp
  rw [realLaplaceTransform_biOrderCaputo A hα1 hβ0 hβ1 hp continuous_id.continuousWithinAt
      (fun t _ ↦ differentiableAt_id) (integrableOn_exp_neg_mul_id_Ioi hp)
      (by rw [hderiv1]; exact integrableOn_exp_neg_mul_const_Ioi hp 1),
    realLaplaceTransform_id hp, id_eq, sub_zero, sq]
  field_simp [hp.ne']

/-- Sumudu evaluation of `biOrderCaputo` on the identity function $f(t) = t$ for $\alpha < 1$,
$\beta \in (0, 1)$, and $u > 0$. -/
theorem sumuduTransform_biOrderCaputo_id (A : ℝ → ℝ) {α β u : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u) :
    sumuduTransform (biOrderCaputo A α β 0 id) u =
      biOrderPrefactor A α β * u * sumuduTransform (biOrderKernelBase α β) u := by
  rw [sumuduTransform_biOrderCaputo A hα1 hβ0 hβ1 hu continuous_id.continuousWithinAt
      (fun t _ ↦ differentiableAt_id)
      ((integrableOn_sumuduTransform_iff hu).mpr
        (integrableOn_exp_neg_mul_id_Ioi (inv_pos.mpr hu)))
      (by
        have hderiv1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext t; simp
        rw [hderiv1]
        exact (integrableOn_sumuduTransform_iff hu).mpr
          (integrableOn_exp_neg_mul_const_Ioi (inv_pos.mpr hu) 1)),
    sumuduTransform_id, id_eq, sub_zero]
  ring

/-! ### Valid Prabhakar Laplace Identity (Single-Order Exponent) -/

/-- Prabhakar Laplace specialization for $\beta \in (0, 1)$, $p, \delta, s > 0$, and coupling
parameter $a = -\frac{\beta}{1 - \beta}$ satisfying $\frac{\beta}{1 - \beta} < s^\beta$. -/
theorem realLaplaceTransform_prabhakar_eq_gamma_case {β p δ s : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hδ : 0 < δ) (hs : 0 < s)
    (hdom : β / (1 - β) < s ^ β) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (p - 1) * Real.prabhakar β p δ (-(β / (1 - β)) * t ^ β)) s =
      s ^ (β * δ - p) / (s ^ β + β / (1 - β)) ^ δ := by
  have habs : |-(β / (1 - β))| < s ^ β := by
    rwa [abs_neg, abs_of_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le)]
  simpa only [sub_neg_eq_add] using
    LaplaceTransform.realLaplaceTransform_rpow_mul_prabhakar hβ0 hp hδ hs habs

/-- Single-order Atangana–Baleanu kernel Laplace specialization ($\delta = 1$, $p = 1 - \alpha$,
time argument $t^\beta$ rather than $t^{\beta + \alpha}$) for $\alpha < 1$,
$\beta \in (0, 1)$, and $s > 0$ with $\frac{\beta}{1 - \beta} < s^\beta$. -/
theorem realLaplaceTransform_mittagLeffler_kernel_single_order {α β s : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s)
    (hdom : β / (1 - β) < s ^ β) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ t ^ (-α) * Real.mittagLeffler β (1 - α) (-(β / (1 - β)) * t ^ β)) s =
      s ^ (β + α - 1) / (s ^ β + β / (1 - β)) := by
  have hp : 0 < 1 - α := sub_pos.mpr hα1
  have h := realLaplaceTransform_prabhakar_eq_gamma_case hβ0 hβ1 hp zero_lt_one hs hdom
  simpa only [show (1 - α) - 1 = -α by ring, Real.prabhakar_one_gamma, mul_one,
    Real.rpow_one, show β - (1 - α) = β + α - 1 by ring] using h

/-! ### Wright Series Definitions and Section 3 Errata Counterexamples -/

/-- General Fox–Wright $r$-th term $\frac{\prod_j \Gamma(a_j + A_j r)}{\prod_j \Gamma(b_j + B_j r)}
\frac{z^r}{r!}$ with parameter lists `(a_j, A_j)` and `(b_j, B_j)`. -/
noncomputable def wrightTerm (num den : List (ℝ × ℝ)) (z : ℝ) (r : ℕ) : ℝ :=
  ((num.map (fun p : ℝ × ℝ ↦ Real.Gamma (p.1 + p.2 * (r : ℝ)))).prod /
    (den.map (fun p : ℝ × ℝ ↦ Real.Gamma (p.1 + p.2 * (r : ℝ)))).prod) *
      (z ^ r / (r.factorial : ℝ))

/-- Definitional unfolding of `wrightTerm`. -/
lemma wrightTerm_def (num den : List (ℝ × ℝ)) (z : ℝ) (r : ℕ) :
    wrightTerm num den z r =
      ((num.map (fun p : ℝ × ℝ ↦ Real.Gamma (p.1 + p.2 * (r : ℝ)))).prod /
        (den.map (fun p : ℝ × ℝ ↦ Real.Gamma (p.1 + p.2 * (r : ℝ)))).prod) *
          (z ^ r / (r.factorial : ℝ)) := rfl

/-- Polynomial-factor denominator product $\prod_{j=1}^q r (b_j + B_j r)$ in the
polynomial-ratio ${}_p\Psi_q$ expression. -/
noncomputable def paperWrightDenom (den : List (ℝ × ℝ)) (r : ℕ) : ℝ :=
  (den.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod

/-- Definitional unfolding of `paperWrightDenom`. -/
lemma paperWrightDenom_def (den : List (ℝ × ℝ)) (r : ℕ) :
    paperWrightDenom den r =
      (den.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod := rfl

/-- Polynomial-factor $r$-th term using $r (a_j + A_j r)$ and $r (b_j + B_j r)$ in place of
Gamma functions. -/
noncomputable def paperWrightTerm (num den : List (ℝ × ℝ)) (z : ℝ) (r : ℕ) : ℝ :=
  ((num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod /
    paperWrightDenom den r) * (z ^ r / (r.factorial : ℝ))

/-- Definitional unfolding of `paperWrightTerm`. -/
lemma paperWrightTerm_def (num den : List (ℝ × ℝ)) (z : ℝ) (r : ℕ) :
    paperWrightTerm num den z r =
      ((num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod /
        paperWrightDenom den r) * (z ^ r / (r.factorial : ℝ)) := rfl

/-- For any nonempty denominator parameter list `den ≠ []`, the polynomial-factor denominator
`paperWrightDenom den 0` vanishes identically at $r = 0$. -/
theorem paperWrightDenom_zero {den : List (ℝ × ℝ)} (hden : den ≠ []) :
    paperWrightDenom den 0 = 0 := by
  rcases den with _ | ⟨p, ps⟩
  · exact (hden rfl).elim
  · simp [paperWrightDenom_def]

/-- Counterexample showing `wrightTerm` differs strictly from `paperWrightTerm` at $r = 2$,
$z = 1$, both for `num = [(2, 1)]`, `den = [(1, 2)]` and for `num = [(1, 1), (1/2, 1)]`,
`den = [(1, 1/2)]`. -/
theorem wrightTerm_ne_paperWrightTerm :
    wrightTerm [(2, 1)] [(1, 2)] 1 2 ≠ paperWrightTerm [(2, 1)] [(1, 2)] 1 2 ∧
      wrightTerm [(1, 1), (1 / 2, 1)] [(1, 1 / 2)] 1 2 ≠
        paperWrightTerm [(1, 1), (1 / 2, 1)] [(1, 1 / 2)] 1 2 := by
  refine ⟨?_, ?_⟩
  · rw [wrightTerm_def, paperWrightTerm_def, paperWrightDenom_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      one_pow, Nat.factorial_two, Nat.cast_ofNat]
    have h4 : Real.Gamma (2 + 1 * (2 : ℝ)) = 6 := by
      rw [show (2 + 1 * (2 : ℝ) : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have h5 : Real.Gamma (1 + 2 * (2 : ℝ)) = 24 := by
      rw [show (1 + 2 * (2 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [h4, h5]
    norm_num
  · rw [wrightTerm_def, paperWrightTerm_def, paperWrightDenom_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      one_pow, Nat.factorial_two, Nat.cast_ofNat]
    have h3 : Real.Gamma (1 + 1 * (2 : ℝ)) = 2 := by
      rw [show (1 + 1 * (2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have h2 : Real.Gamma (1 + 1 / 2 * (2 : ℝ)) = 1 := by
      rw [show (1 + 1 / 2 * (2 : ℝ) : ℝ) = 2 by norm_num, Real.Gamma_two]
    have h52 : Real.Gamma (1 / 2 + 1 * (2 : ℝ)) = 3 / 4 * √Real.pi := by
      rw [show (1 / 2 + 1 * (2 : ℝ) : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [h3, h2, h52]
    have hsqrt : √Real.pi ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
    intro heq
    have hlt : 2 * (3 / 4 * √Real.pi) / 1 * (1 / 2) <
        ((2 : ℝ) * (1 + 1 * 2) * (2 * (1 / 2 + 1 * 2))) / (2 * (1 + 1 / 2 * 2)) * (1 / 2) := by
      linarith
    exact hlt.ne heq

/-- For any denominator list of nonzero pairs, the literal polynomial-ratio series
`paperWrightTerm num den z` is summable for every $z \in \mathbb{R}$. -/
theorem summable_paperWrightTerm (num den : List (ℝ × ℝ)) (z : ℝ)
    (hden : ∀ p ∈ den, p.1 ≠ 0 ∨ p.2 ≠ 0) :
    Summable (paperWrightTerm num den z) := by
  let M : ℝ := ((num.map (fun p : ℝ × ℝ ↦ |p.1| + |p.2|)).prod)
  have hnum_le : ∀ r : ℕ, 1 ≤ r →
      |(num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod| ≤
        M * ((r : ℝ) ^ 2) ^ num.length := by
    intro r hr
    dsimp only [M]
    induction num with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, abs_mul]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have hterm : |(r : ℝ)| * |p.1 + p.2 * (r : ℝ)| ≤ (|p.1| + |p.2|) * (r : ℝ) ^ 2 := by
        rw [abs_of_nonneg (Nat.cast_nonneg r)]
        have h1 : |p.1 + p.2 * (r : ℝ)| ≤ (|p.1| + |p.2|) * (r : ℝ) := by
          calc |p.1 + p.2 * (r : ℝ)| ≤ |p.1| + |p.2 * (r : ℝ)| := abs_add_le _ _
            _ = |p.1| + |p.2| * (r : ℝ) := by
                rw [abs_mul p.2 (r : ℝ), abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
            _ ≤ |p.1| * (r : ℝ) + |p.2| * (r : ℝ) := by
                gcongr
                exact le_mul_of_one_le_right (abs_nonneg p.1) hr1
            _ = (|p.1| + |p.2|) * (r : ℝ) := by ring
        calc (r : ℝ) * |p.1 + p.2 * (r : ℝ)|
            ≤ (r : ℝ) * ((|p.1| + |p.2|) * (r : ℝ)) := by gcongr
          _ = (|p.1| + |p.2|) * (r : ℝ) ^ 2 := by ring
      have hM_nn : 0 ≤ (ps.map (fun p : ℝ × ℝ ↦ |p.1| + |p.2|)).prod :=
        List.prod_nonneg fun x hx ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          positivity
      calc |(r : ℝ)| * |p.1 + p.2 * (r : ℝ)| *
              |(ps.map (fun q : ℝ × ℝ ↦ (r : ℝ) * (q.1 + q.2 * (r : ℝ)))).prod|
          ≤ ((|p.1| + |p.2|) * (r : ℝ) ^ 2) *
              ((ps.map (fun q : ℝ × ℝ ↦ |q.1| + |q.2|)).prod * ((r : ℝ) ^ 2) ^ ps.length) :=
            mul_le_mul hterm ih (abs_nonneg _) (by positivity)
        _ = (|p.1| + |p.2|) * (ps.map (fun q : ℝ × ℝ ↦ |q.1| + |q.2|)).prod *
              (((r : ℝ) ^ 2) ^ ps.length * (r : ℝ) ^ 2) := by ring
  have hden_ge : ∃ N : ℕ, ∀ r ≥ N, 1 ≤ |paperWrightDenom den r| := by
    have hfactor : ∀ p : ℝ × ℝ, (p.1 ≠ 0 ∨ p.2 ≠ 0) →
        ∃ N : ℕ, ∀ r ≥ N, 1 ≤ |(r : ℝ) * (p.1 + p.2 * (r : ℝ))| := fun p hp ↦ by
      by_cases hp2z : p.2 = 0
      · have hp1 : p.1 ≠ 0 := hp.resolve_right (not_not.mpr hp2z)
        refine ⟨Nat.ceil |p.1|⁻¹ + 1, fun r hr ↦ ?_⟩
        have hc2 : |p.1|⁻¹ < (r : ℝ) :=
          (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil |p.1|⁻¹ < r))
        have hr1 : 1 < (r : ℝ) * |p.1| :=
          (inv_lt_iff_one_lt_mul₀ (abs_pos.mpr hp1)).mp hc2
        simpa [hp2z, abs_mul, abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)] using hr1.le
      · have hB : 0 < |p.2| := abs_pos.mpr hp2z
        refine ⟨Nat.ceil ((|p.1| + 1) / |p.2|) + 1, fun r hr ↦ ?_⟩
        have hr0 : (1 : ℝ) ≤ (r : ℝ) := by
          have : 1 ≤ r := by omega
          exact_mod_cast this
        have hlin : (|p.1| + 1) / |p.2| ≤ (r : ℝ) :=
          (Nat.le_ceil _).trans
            (by exact_mod_cast (by omega : Nat.ceil ((|p.1| + 1) / |p.2|) ≤ r))
        have hrev : 1 ≤ |p.1 + p.2 * (r : ℝ)| := by
          have h1 : |p.2| * (r : ℝ) - |p.1| ≤ |p.1 + p.2 * (r : ℝ)| := by
            have h := abs_sub_abs_le_abs_sub (p.2 * (r : ℝ)) (-p.1)
            rw [sub_neg_eq_add, add_comm (p.2 * (r : ℝ)) p.1, abs_neg, abs_mul p.2 (r : ℝ),
              abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)] at h
            exact h
          have h2 : |p.1| + 1 ≤ |p.2| * (r : ℝ) := by
            rwa [div_le_iff₀ hB, mul_comm] at hlin
          linarith
        rw [abs_mul (r : ℝ), abs_of_nonneg (a := (r : ℝ)) (Nat.cast_nonneg r)]
        exact one_le_mul_of_one_le_of_one_le hr0 hrev
    clear hnum_le M
    induction den with
    | nil => exact ⟨0, fun r _ ↦ by simp [paperWrightDenom_def]⟩
    | cons p ps ih =>
      obtain ⟨N₁, hN₁⟩ := hfactor p (hden p List.mem_cons_self)
      obtain ⟨N₂, hN₂⟩ := ih fun q hq ↦ hden q (List.mem_cons_of_mem p hq)
      refine ⟨max N₁ N₂, fun r hr ↦ ?_⟩
      rw [paperWrightDenom_def, List.map_cons, List.prod_cons, abs_mul]
      exact one_le_mul_of_one_le_of_one_le (hN₁ r ((le_max_left _ _).trans hr))
        (by simpa [paperWrightDenom_def] using hN₂ r ((le_max_right _ _).trans hr))
  obtain ⟨N, hN⟩ := hden_ge
  let k : ℕ := 2 * num.length
  have hsum_exp : Summable fun r : ℕ ↦ (M * (2 ^ k * |z|) ^ r) / (r.factorial : ℝ) := by
    refine (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (2 ^ k * |z|)).mul_left M |>.congr
      fun r ↦ ?_
    ring
  rw [← summable_nat_add_iff (max N 1)]
  refine (hsum_exp.comp_injective (add_left_injective (max N 1))).of_norm_bounded fun m ↦ ?_
  let r := m + max N 1
  have hr1 : 1 ≤ r := (le_max_right N 1).trans (Nat.le_add_left _ _)
  have hrN : N ≤ r := (le_max_left N 1).trans (Nat.le_add_left _ _)
  rw [Function.comp_apply, Real.norm_eq_abs, paperWrightTerm_def, abs_mul, abs_div, abs_div,
    abs_pow, Nat.abs_cast]
  have hden1 : 1 ≤ |paperWrightDenom den r| := hN r hrN
  have hnum1 : |(num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod| ≤
      M * ((r : ℝ) ^ 2) ^ num.length := hnum_le r hr1
  have hr_pow : ((r : ℝ) ^ 2) ^ num.length ≤ (2 ^ k) ^ r := by
    have hr2 : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast (Nat.lt_pow_self (a := 2) (by omega) (n := r)).le
    have hpow : (r : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ r := by
      calc (r : ℝ) ^ k ≤ ((2 : ℝ) ^ r) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg r) hr2 k
        _ = ((2 : ℝ) ^ k) ^ r := by rw [← pow_mul, mul_comm r k, pow_mul]
    simpa only [k, pow_mul] using hpow
  have hM0 : 0 ≤ M := List.prod_nonneg fun x hx ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    positivity
  have hdiv_le : |(num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod| /
      |paperWrightDenom den r| ≤ M * (2 ^ k) ^ r := by
    calc _ ≤ |(num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden1
      _ = |(num.map (fun p : ℝ × ℝ ↦ (r : ℝ) * (p.1 + p.2 * (r : ℝ)))).prod| := div_one _
      _ ≤ M * ((r : ℝ) ^ 2) ^ num.length := hnum1
      _ ≤ M * (2 ^ k) ^ r := mul_le_mul_of_nonneg_left hr_pow hM0
  calc _ ≤ (M * (2 ^ k) ^ r) * (|z| ^ r / (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv_le (by positivity)
    _ = M * (2 ^ k * |z|) ^ r / (r.factorial : ℝ) := by rw [mul_pow]; ring

private lemma real_log_Gamma_stirling_abs_le {t : ℝ} (ht : 1 ≤ t) :
    |Real.log (Real.Gamma t) -
        ((t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2)| ≤ 2 := by
  have hδ0 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hδπ : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have harg : |((t : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero]
    linarith [Real.pi_pos]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le hδ0 hδπ harg ht0
  have hGt : ‖Complex.Gamma (t : ℂ)‖ = Real.Gamma t := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg
      (Real.Gamma_pos_of_pos (by linarith)).le]
  have hnt : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hGt, hnt, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  exact hst.trans (div_le_self zero_le_two ht)

/-- Unified Stirling divergence criterion: for all $0 < b < a$, $c_1, c_2 \in \mathbb{R}$, and
$z \ne 0$, the Gamma-ratio power series
$\sum_{r=0}^\infty \frac{\Gamma(a r + c_1)}{\Gamma(b r + c_2)} z^r$ diverges because its terms
grow beyond $1$ in magnitude. -/
theorem not_summable_gamma_ratio_mul_pow {a b c₁ c₂ z : ℝ}
    (hb : 0 < b) (hba : b < a) (hz : z ≠ 0) :
    ¬ Summable fun r : ℕ ↦ (Real.Gamma (a * r + c₁) / Real.Gamma (b * r + c₂)) * z ^ r := by
  intro hsum
  have htend0 : Tendsto
      (fun r : ℕ ↦ |(Real.Gamma (a * r + c₁) / Real.Gamma (b * r + c₂)) * z ^ r|) atTop (𝓝 0) :=
    by simpa using hsum.tendsto_atTop_zero.abs
  have hab : 0 < a - b := sub_pos.mpr hba
  have hz_abs : 0 < |z| := abs_pos.mpr hz
  have hy_lim : Tendsto (fun r : ℕ ↦ b * (r : ℝ) + c₂) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hb).atTop_add tendsto_const_nhds
  have hy_log : Tendsto (fun r : ℕ ↦ Real.log (b * (r : ℝ) + c₂)) atTop atTop :=
    Real.tendsto_log_atTop.comp hy_lim
  have hxy_lim : Tendsto (fun r : ℕ ↦ (a - b) / 2 * (r : ℝ) + (c₁ - c₂)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hab)).atTop_add tendsto_const_nhds
  have hev : ∀ᶠ r : ℕ in atTop,
      1 ≤ |(Real.Gamma (a * r + c₁) / Real.Gamma (b * r + c₂)) * z ^ r| := by
    have h1 := hy_lim.eventually_ge_atTop (1 : ℝ)
    have h2 := hxy_lim.eventually_ge_atTop (0 : ℝ)
    have h3 := hy_log.eventually_ge_atTop (1 + (2 / (a - b)) * (|(Real.log |z|)| + 1))
    have h4 := eventually_ge_atTop (4 : ℕ)
    filter_upwards [h1, h2, h3, h4] with r hy1 hxy0 hlog_y hr4
    let x : ℝ := a * r + c₁
    let y : ℝ := b * r + c₂
    have hxy_sub : (a - b) / 2 * (r : ℝ) ≤ x - y := by
      dsimp only [x, y]
      linarith
    have hyx : y ≤ x := by
      have hnn : 0 ≤ (a - b) / 2 * (r : ℝ) := mul_nonneg (half_pos hab).le (Nat.cast_nonneg r)
      linarith
    have hx1 : 1 ≤ x := hy1.trans hyx
    have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
    have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
    have hsx := real_log_Gamma_stirling_abs_le hx1
    have hsy := real_log_Gamma_stirling_abs_le hy1
    have hlog_x : (x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 - 2 ≤
        Real.log (Real.Gamma x) := (abs_le.mp hsx).1 |> fun h ↦ by linarith
    have hlog_y_ub : Real.log (Real.Gamma y) ≤
        (y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2 + 2 :=
      (abs_le.mp hsy).2 |> fun h ↦ by linarith
    have hlog_diff : (x - 1 / 2) * Real.log x - (y - 1 / 2) * Real.log y - (x - y) - 4 ≤
        Real.log (Real.Gamma x) - Real.log (Real.Gamma y) := by linarith
    have hlog_alg : (x - y) * Real.log y ≤
        (x - 1 / 2) * Real.log x - (y - 1 / 2) * Real.log y := by
      have hlog_mono : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
      have hx_half : 0 ≤ x - 1 / 2 := by linarith
      calc (x - y) * Real.log y
          = (x - 1 / 2) * Real.log y - (y - 1 / 2) * Real.log y := by ring
        _ ≤ (x - 1 / 2) * Real.log x - (y - 1 / 2) * Real.log y := by
            linarith [mul_le_mul_of_nonneg_left hlog_mono hx_half]
    have hlog_xy_prod : (r : ℝ) * (|(Real.log |z|)| + 1) ≤ (x - y) * (Real.log y - 1) := by
      have hC_pos : 0 ≤ (2 / (a - b)) * (|(Real.log |z|)| + 1) := by positivity
      calc (r : ℝ) * (|(Real.log |z|)| + 1)
          = ((a - b) / 2 * (r : ℝ)) * ((2 / (a - b)) * (|(Real.log |z|)| + 1)) := by
            field_simp [hab.ne']
        _ ≤ (x - y) * (Real.log y - 1) :=
            mul_le_mul hxy_sub (by linarith) hC_pos (by linarith)
    have hr4' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
    have hterm_pos : 0 < |(Real.Gamma x / Real.Gamma y) * z ^ r| := by
      rw [abs_mul, abs_pow, abs_of_pos (div_pos hGx hGy)]
      exact mul_pos (div_pos hGx hGy) (pow_pos hz_abs r)
    have hlog_term : 0 ≤ Real.log |(Real.Gamma x / Real.Gamma y) * z ^ r| := by
      rw [abs_mul, abs_pow, abs_of_pos (div_pos hGx hGy),
        Real.log_mul (div_pos hGx hGy).ne' (pow_pos hz_abs r).ne',
        Real.log_div hGx.ne' hGy.ne', Real.log_pow]
      have hsum_abs : 0 ≤ |(Real.log |z|)| + Real.log |z| := by
        linarith [neg_le_abs (Real.log |z|)]
      calc (0 : ℝ) ≤ (r : ℝ) - 4 := by linarith
        _ ≤ (r : ℝ) * (|(Real.log |z|)| + 1) + (r : ℝ) * Real.log |z| - 4 := by
            have : 0 ≤ (r : ℝ) * (|(Real.log |z|)| + Real.log |z|) :=
              mul_nonneg (Nat.cast_nonneg r) hsum_abs
            linarith
        _ ≤ (x - y) * (Real.log y - 1) + (r : ℝ) * Real.log |z| - 4 := by linarith
        _ ≤ Real.log (Real.Gamma x) - Real.log (Real.Gamma y) + (r : ℝ) * Real.log |z| := by
            linarith
    rw [← Real.exp_log hterm_pos]
    exact Real.one_le_exp hlog_term
  have hlt : ∀ᶠ r : ℕ in atTop,
      |(Real.Gamma (a * r + c₁) / Real.Gamma (b * r + c₂)) * z ^ r| < 1 :=
    htend0.eventually (Iio_mem_nhds one_pos)
  obtain ⟨r, hr1, hr2⟩ := (hev.and hlt).exists
  linarith

/-- Divergence of the Gamma-ratio Fox–Wright series for all $\alpha, \beta > 0$ and $z \ne 0$:
the upper growth rate $\alpha + \beta$ exceeds the lower growth rate $\beta$. -/
theorem not_summable_wrightTerm {α β z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hz : z ≠ 0) :
    ¬ Summable (wrightTerm [(1, 1), (1 - α, α + β)] [(1, β)] z) := by
  have heq : wrightTerm [(1, 1), (1 - α, α + β)] [(1, β)] z =
      fun r : ℕ ↦ (Real.Gamma ((α + β) * r + (1 - α)) / Real.Gamma (β * r + 1)) * z ^ r := by
    ext r
    rw [wrightTerm_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hfac : Real.Gamma (1 + 1 * (r : ℝ)) = (r.factorial : ℝ) := by
      rw [one_mul, add_comm, Real.Gamma_nat_eq_factorial]
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    rw [hfac, add_comm (1 - α), add_comm (1 : ℝ)]
    field_simp [hfac_ne]
  rw [heq]
  exact not_summable_gamma_ratio_mul_pow hβ (by linarith) hz

/-- Divergence of the ${}_2\Psi_1$ series for the Laplace transform of
$t^{-\alpha} E_\beta\bigl(-\frac{\beta}{1-\beta} t^{\beta+\alpha}\bigr)$: `wrightTerm` diverges
for every $\alpha > 0$, $\beta \in (0, 1)$, and $s > 0$. -/
theorem not_summable_paperLaplaceWright_eq242 {α β s : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) :
    ¬ Summable (wrightTerm [(1, 1), (1 - α, α + β)] [(1, β)]
      (-(β / (1 - β)) * s ^ (-(α + β)))) := by
  have hz : -(β / (1 - β)) * s ^ (-(α + β)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hβ0.ne' (sub_pos.mpr hβ1).ne'))
      (Real.rpow_pos_of_pos hs _).ne'
  exact not_summable_wrightTerm hα0 hβ0 hz

/-- Divergence of the ${}_2\Psi_1$ series with parameters `[(1, 1), (1, α + β)]` and
`[(1, β)]` for every $\alpha > 0$, $\beta \in (0, 1)$, and $s > 0$. -/
theorem not_summable_paperLaplaceWright_eq264 {α β s : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) :
    ¬ Summable (wrightTerm [(1, 1), (1, α + β)] [(1, β)]
      (-(β / (1 - β)) * s ^ (-(α + β)))) := by
  have hz : -(β / (1 - β)) * s ^ (-(α + β)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hβ0.ne' (sub_pos.mpr hβ1).ne'))
      (Real.rpow_pos_of_pos hs _).ne'
  have heq : wrightTerm [(1, 1), (1, α + β)] [(1, β)] (-(β / (1 - β)) * s ^ (-(α + β))) =
      fun r : ℕ ↦ (Real.Gamma ((α + β) * r + 1) / Real.Gamma (β * r + 1)) *
        (-(β / (1 - β)) * s ^ (-(α + β))) ^ r := by
    ext r
    rw [wrightTerm_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hfac : Real.Gamma (1 + 1 * (r : ℝ)) = (r.factorial : ℝ) := by
      rw [one_mul, add_comm, Real.Gamma_nat_eq_factorial]
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    rw [hfac, add_comm (1 : ℝ), add_comm (1 : ℝ)]
    field_simp [hfac_ne]
  rw [heq]
  exact not_summable_gamma_ratio_mul_pow hβ0 (by linarith) hz

/-- Divergence of the Sumudu termwise series with denominator $\Gamma(\alpha j + 1)$ for every
$\alpha > 0$, $\beta \in (0, 1)$, and $u > 0$. -/
theorem not_summable_paperSumudu_eq469 {α β u : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u) :
    ¬ Summable (fun j : ℕ ↦
      (-(β / (1 - β)) * u ^ (β + α)) ^ j *
        Real.Gamma (α * j + β * j - α + 1) / Real.Gamma (α * j + 1)) := by
  have hz : -(β / (1 - β)) * u ^ (β + α) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hβ0.ne' (sub_pos.mpr hβ1).ne'))
      (Real.rpow_pos_of_pos hu _).ne'
  have heq : (fun j : ℕ ↦
        (-(β / (1 - β)) * u ^ (β + α)) ^ j *
          Real.Gamma (α * j + β * j - α + 1) / Real.Gamma (α * j + 1)) =
      fun j : ℕ ↦ (Real.Gamma ((α + β) * j + (1 - α)) / Real.Gamma (α * j + 1)) *
        (-(β / (1 - β)) * u ^ (β + α)) ^ j := by
    ext j
    rw [show α * (j : ℝ) + β * j - α + 1 = (α + β) * j + (1 - α) by ring]
    ring
  rw [heq]
  exact not_summable_gamma_ratio_mul_pow hα0 (by linarith) hz

/-- Even after replacing $\Gamma(\alpha j + 1)$ by the Mittag-Leffler denominator
$\Gamma(\beta j + 1)$, the swapped Sumudu series diverges for every $\alpha > 0$,
$\beta \in (0, 1)$, and $u > 0$. -/
theorem not_summable_sumuduSeries_correctedGamma {α β u : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u) :
    ¬ Summable (fun j : ℕ ↦
      (-(β / (1 - β)) * u ^ (β + α)) ^ j *
        Real.Gamma (α * j + β * j - α + 1) / Real.Gamma (β * j + 1)) := by
  have hz : -(β / (1 - β)) * u ^ (β + α) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hβ0.ne' (sub_pos.mpr hβ1).ne'))
      (Real.rpow_pos_of_pos hu _).ne'
  have heq : (fun j : ℕ ↦
        (-(β / (1 - β)) * u ^ (β + α)) ^ j *
          Real.Gamma (α * j + β * j - α + 1) / Real.Gamma (β * j + 1)) =
      fun j : ℕ ↦ (Real.Gamma ((α + β) * j + (1 - α)) / Real.Gamma (β * j + 1)) *
        (-(β / (1 - β)) * u ^ (β + α)) ^ j := by
    ext j
    rw [show α * (j : ℝ) + β * j - α + 1 = (α + β) * j + (1 - α) by ring]
    ring
  rw [heq]
  exact not_summable_gamma_ratio_mul_pow hβ0 (by linarith) hz

private lemma biOrderPrefactor_ne_zero {A : ℝ → ℝ} {α β : ℝ}
    (hA : A β ≠ 0) (hα1 : α < 1) (hβ1 : β < 1) :
    biOrderPrefactor A α β ≠ 0 := by
  rw [biOrderPrefactor_def]
  exact div_ne_zero (div_ne_zero hA (sub_pos.mpr hβ1).ne')
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'

/-- Distinctness of the Laplace transforms of ${}_0^{AR} D_t^{\alpha, \beta} 1$ and
${}_0^{AR} D_t^{\alpha, \beta} 2$ whenever $A(\beta) \ne 0$, $\alpha, \beta \in (0, 1)$,
and $p > 0$, demonstrating that any $F(p)$-independent expression cannot equal
$\mathcal{L}_{\mathbb{R}}\{{}_0^{AR} D_t^{\alpha, \beta} f\}(p)$. -/
theorem realLaplaceTransform_biOrderRL_one_ne_two {A : ℝ → ℝ} {α β p : ℝ}
    (hA : A β ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (biOrderRL A α β 0 (fun _ ↦ 1)) p ≠
      LaplaceTransform.realLaplaceTransform (biOrderRL A α β 0 (fun _ ↦ 2)) p := by
  rw [realLaplaceTransform_biOrderRL_const A 1 hα0 hα1 hβ0 hβ1 hp,
    realLaplaceTransform_biOrderRL_const A 2 hα0 hα1 hβ0 hβ1 hp]
  have hpref := biOrderPrefactor_ne_zero hA hα1 hβ1
  have hL : 0 < LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p :=
    realLaplaceTransform_biOrderKernelBase_pos hα1 hβ0 hβ1 hp
  intro heq
  have h0 : biOrderPrefactor A α β *
      LaplaceTransform.realLaplaceTransform (biOrderKernelBase α β) p = 0 := by
    linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hpref h1
  · exact hL.ne' h2

/-- Distinctness of the Sumudu transforms of ${}_0^{AR} D_t^{\alpha, \beta} 1$ and
${}_0^{AR} D_t^{\alpha, \beta} 2$ whenever $A(\beta) \ne 0$, $\alpha, \beta \in (0, 1)$,
and $u > 0$, demonstrating that any $\mathcal{S}\{f\}(u)$-independent expression cannot equal
$\mathcal{S}\{{}_0^{AR} D_t^{\alpha, \beta} f\}(u)$. -/
theorem sumuduTransform_biOrderRL_one_ne_two {A : ℝ → ℝ} {α β u : ℝ}
    (hA : A β ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hu : 0 < u) :
    sumuduTransform (biOrderRL A α β 0 (fun _ ↦ 1)) u ≠
      sumuduTransform (biOrderRL A α β 0 (fun _ ↦ 2)) u := by
  rw [sumuduTransform_biOrderRL_const A 1 hα0 hα1 hβ0 hβ1 hu,
    sumuduTransform_biOrderRL_const A 2 hα0 hα1 hβ0 hβ1 hu]
  have hpref := biOrderPrefactor_ne_zero hA hα1 hβ1
  have hS : 0 < sumuduTransform (biOrderKernelBase α β) u :=
    sumuduTransform_biOrderKernelBase_pos hα1 hβ0 hβ1 hu
  intro heq
  have h0 : biOrderPrefactor A α β * sumuduTransform (biOrderKernelBase α β) u = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hpref h1
  · exact hS.ne' h2

/-- Operator separation in the Sumudu domain: on any nonzero constant function $f(t) = c \ne 0$,
the Sumudu transform of `biOrderCaputo` is $0$ whereas that of `biOrderRL` is nonzero whenever
$A(\beta) \ne 0$, $\alpha, \beta \in (0, 1)$, and $u > 0$. -/
theorem sumuduTransform_biOrderCaputo_const_ne_biOrderRL {A : ℝ → ℝ} {α β c u : ℝ}
    (hA : A β ≠ 0) (hc : c ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hu : 0 < u) :
    sumuduTransform (biOrderCaputo A α β 0 (fun _ ↦ c)) u = 0 ∧
      sumuduTransform (biOrderRL A α β 0 (fun _ ↦ c)) u ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hzero : biOrderCaputo A α β 0 (fun _ ↦ c) = 0 := by
      ext t
      exact biOrderCaputo_const A α β 0 c t
    rw [hzero, sumuduTransform_zero]
  · rw [sumuduTransform_biOrderRL_const A c hα0 hα1 hβ0 hβ1 hu]
    exact mul_ne_zero (mul_ne_zero (biOrderPrefactor_ne_zero hA hα1 hβ1) hc)
      (sumuduTransform_biOrderKernelBase_pos hα1 hβ0 hβ1 hu).ne'

/-- Counterexample showing that adding a spurious factor $u^{-1}$ to the convolution product
disagrees with $\mathcal{S}\{{}_0^{AR} D_t^{\alpha, \beta} 1\}(u)$ for every $u > 0$ with
$u \ne 1$, $\alpha, \beta \in (0, 1)$, and $A(\beta) \ne 0$. -/
theorem not_sumuduTransform_biOrderRL_eq_paper_eq428 {A : ℝ → ℝ} {α β u : ℝ}
    (hA : A β ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hu : 0 < u) (hu1 : u ≠ 1) :
    sumuduTransform (biOrderRL A α β 0 (fun _ ↦ 1)) u ≠
      biOrderPrefactor A α β * u⁻¹ * sumuduTransform (fun _ ↦ 1) u *
        sumuduTransform (biOrderKernelBase α β) u := by
  rw [sumuduTransform_biOrderRL_const A 1 hα0 hα1 hβ0 hβ1 hu, sumuduTransform_const, mul_one]
  have hpref := biOrderPrefactor_ne_zero hA hα1 hβ1
  have hS : sumuduTransform (biOrderKernelBase α β) u ≠ 0 :=
    (sumuduTransform_biOrderKernelBase_pos hα1 hβ0 hβ1 hu).ne'
  intro heq
  have hinv : 1 = u⁻¹ := by
    have hmul : (biOrderPrefactor A α β * sumuduTransform (biOrderKernelBase α β) u) * 1 =
        (biOrderPrefactor A α β * sumuduTransform (biOrderKernelBase α β) u) * u⁻¹ := by
      linarith
    exact mul_left_cancel₀ (mul_ne_zero hpref hS) hmul
  exact hu1 (by rw [← inv_inv u, ← hinv, inv_one])

/-- For all $\alpha, \beta > 0$ with $\alpha \ne \beta$, there exists an index $j \in \mathbb{N}$
such that $\Gamma(\alpha j + 1) \ne \Gamma(\beta j + 1)$, showing that substituting
$\Gamma(\alpha j + 1)$ for $\Gamma(\beta j + 1)$ alters the termwise series. -/
theorem exists_nat_Gamma_mul_add_one_ne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hne : α ≠ β) :
    ∃ j : ℕ, Real.Gamma (α * j + 1) ≠ Real.Gamma (β * j + 1) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max α⁻¹ β⁻¹)
  have hj_pos : 0 < (j : ℝ) := by
    have hmax : 0 < max α⁻¹ β⁻¹ := lt_max_of_lt_left (inv_pos.mpr hα)
    exact hmax.trans hj
  have hαj : 2 ≤ α * (j : ℝ) + 1 := by
    have h1 : α⁻¹ < (j : ℝ) := (le_max_left _ _).trans_lt hj
    have h2 : 1 ≤ α * (j : ℝ) := by
      calc (1 : ℝ) = α * α⁻¹ := (mul_inv_cancel₀ hα.ne').symm
        _ ≤ α * (j : ℝ) := mul_le_mul_of_nonneg_left h1.le hα.le
    linarith
  have hβj : 2 ≤ β * (j : ℝ) + 1 := by
    have h1 : β⁻¹ < (j : ℝ) := (le_max_right _ _).trans_lt hj
    have h2 : 1 ≤ β * (j : ℝ) := by
      calc (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
        _ ≤ β * (j : ℝ) := mul_le_mul_of_nonneg_left h1.le hβ.le
    linarith
  refine ⟨j, fun hG ↦ hne ?_⟩
  have hinj := Real.Gamma_strictMonoOn_Ici.injOn (mem_Ici.mpr hαj) (mem_Ici.mpr hβj) hG
  exact mul_right_cancel₀ hj_pos.ne' (by linarith)

/-- Explicit $j = 2$ termwise discrepancy witness at $\alpha = 1/2$, $\beta = 3/4$, and $u = 1$:
using $\Gamma(\alpha j + 1)$ in place of $\Gamma(\beta j + 1)$ changes the $j = 2$ summand
strictly. -/
theorem paperSumudu_eq469_term_two_ne_corrected :
    (-((3 / 4 : ℝ) / (1 - 3 / 4)) * (1 : ℝ) ^ ((3 / 4 : ℝ) + 1 / 2)) ^ 2 *
        Real.Gamma ((1 / 2 : ℝ) * 2 + (3 / 4 : ℝ) * 2 - 1 / 2 + 1) /
        Real.Gamma ((1 / 2 : ℝ) * 2 + 1) ≠
      (-((3 / 4 : ℝ) / (1 - 3 / 4)) * (1 : ℝ) ^ ((3 / 4 : ℝ) + 1 / 2)) ^ 2 *
        Real.Gamma ((1 / 2 : ℝ) * 2 + (3 / 4 : ℝ) * 2 - 1 / 2 + 1) /
        Real.Gamma ((3 / 4 : ℝ) * 2 + 1) := by
  have hlt : Real.Gamma ((1 / 2 : ℝ) * 2 + 1) < Real.Gamma ((3 / 4 : ℝ) * 2 + 1) :=
    Real.Gamma_strictMonoOn_Ici (by norm_num : (2 : ℝ) ≤ (1 / 2 : ℝ) * 2 + 1)
      (by norm_num : (2 : ℝ) ≤ (3 / 4 : ℝ) * 2 + 1) (by norm_num)
  have hnum : (0 : ℝ) < (-((3 / 4 : ℝ) / (1 - 3 / 4)) * (1 : ℝ) ^ ((3 / 4 : ℝ) + 1 / 2)) ^ 2 *
      Real.Gamma ((1 / 2 : ℝ) * 2 + (3 / 4 : ℝ) * 2 - 1 / 2 + 1) := by
    rw [Real.one_rpow, mul_one]
    exact mul_pos (sq_pos_of_ne_zero (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  exact (div_lt_div_of_pos_left hnum (Real.Gamma_pos_of_pos (by norm_num)) hlt).ne'

end Papers.arxiv_1604_05184
