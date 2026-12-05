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

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bi-Order Fractional Kernel and Definitions 1–6

Formalizes the Mittag-Leffler bi-order singular kernel
$k_{\alpha, \beta}(y) = y^{-\alpha} E_\beta(-\frac{\beta}{1 - \beta} y^{\beta + \alpha})$,
its positivity, power-law domination, smoothness on $(0, \infty)$, integrability on bounded and
exponentially damped intervals, and exact convergent antiderivative series, together with all six
bi-order Caputo-type ($AC$) and Riemann–Liouville-type ($AR$) fractional differential operators of
`arXiv:1604.05184`:

- Left-sided operators on $[a, X]$ (`biOrderCaputo`, `biOrderCaputoOrder`, `biOrderRL`,
  `biOrderRLOrder`).
- Right-sided operators on $[X, \infty)$ (`biOrderRightRL`, `biOrderRightRLOne`,
  `biOrderRightCaputo`, `biOrderRightCaputoOne`).
- Whole-half-line operators on $(-\infty, X]$ (`biOrderWeylRL`, `biOrderWeylRLOne`,
  `biOrderWeylCaputo`, `biOrderWeylCaputoOne`).
- Algebraic linearity properties, integrability guarantees for $n = 1$ ($\alpha, \beta \in (0, 1)$),
  explicit evaluation on the identity function, and the non-integrability counterexample for the
  higher-order exponent $1 - \alpha - n$ at $n = 2$.

## Main declarations

- `Papers.«arxiv-1604.05184».biOrderKernelBase`, `Papers.«arxiv-1604.05184».biOrderPrefactor`,
  `Papers.«arxiv-1604.05184».biOrderKernelAntideriv`,
  `Papers.«arxiv-1604.05184».integral_Ioo_biOrderKernelBase_eq_antideriv`
- `Papers.«arxiv-1604.05184».biOrderCaputo`, `Papers.«arxiv-1604.05184».biOrderCaputoOrder`,
  `Papers.«arxiv-1604.05184».biOrderRL`, `Papers.«arxiv-1604.05184».biOrderRLOrder`
- `Papers.«arxiv-1604.05184».biOrderRightRL`, `Papers.«arxiv-1604.05184».biOrderRightCaputo`,
  `Papers.«arxiv-1604.05184».biOrderWeylRL`, `Papers.«arxiv-1604.05184».biOrderWeylCaputo`
- `Papers.«arxiv-1604.05184».biOrderCaputo_id_eq`,
  `Papers.«arxiv-1604.05184».integrableOn_biOrderRight_exp`,
  `Papers.«arxiv-1604.05184».not_integrableOn_literalRight_exp`,
  `Papers.«arxiv-1604.05184».not_integrableOn_biOrderCaputoOrder_two_sq`,
  `Papers.«arxiv-1604.05184».not_integrableOn_biOrderRLOrder_two_one`

## Source correspondence

In `main.tex` (Section 2):
- Definition 1: `biOrderCaputoOrder`, `biOrderCaputo`, `biOrderCaputoOrder_one`,
  `not_integrableOn_biOrderCaputoOrder_two_sq`
- Definition 2: `biOrderRLOrder`, `biOrderRL`, `biOrderRLOrder_one`,
  `not_integrableOn_biOrderRLOrder_two_one`
- Definition 3: `biOrderRightRL`, `biOrderRightRLOne`, `biOrderRightRL_one`,
  `integrableOn_biOrderRight_exp`, `not_integrableOn_literalRight_exp`
- Definition 4: `biOrderRightCaputo`, `biOrderRightCaputoOne`, `biOrderRightCaputo_one`,
  `integrableOn_biOrderRight_exp`, `not_integrableOn_literalRight_exp`
- Definition 5: `biOrderWeylRL`, `biOrderWeylRLOne`, `biOrderWeylRL_one`
- Definition 6: `biOrderWeylCaputo`, `biOrderWeylCaputoOne`, `biOrderWeylCaputo_one`

## Formalization notes

- For $n \ge 2$ and $n - 1 < \alpha < n$, the exponent $1 - \alpha - n \le -2$ is non-integrable at
  $t = x$ (`not_integrableOn_biOrderCaputoOrder_two_sq`, `not_integrableOn_biOrderRLOrder_two_one`).
- Definitions 3 and 4 write $(x - t)^{\beta + \alpha}$ instead of $(t - x)^{\beta + \alpha}$ on
  $[x, \infty)$ (`integrableOn_biOrderRight_exp`, `not_integrableOn_literalRight_exp`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

namespace Papers.arxiv_1604_05184

/-! ### Bi-Order Mittag-Leffler Kernel and Exact Antiderivative -/

/-- The normalized bi-order Mittag-Leffler kernel
$k_{\alpha, \beta}(y) = y^{-\alpha} E_\beta\bigl(-\frac{\beta}{1 - \beta} y^{\beta + \alpha}\bigr)$
for $\alpha, \beta, y \in \mathbb{R}$. -/
noncomputable def biOrderKernelBase (α β y : ℝ) : ℝ :=
  y ^ (-α) * Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α))

/-- Definitional unfolding of `biOrderKernelBase`. -/
lemma biOrderKernelBase_def (α β y : ℝ) :
    biOrderKernelBase α β y =
      y ^ (-α) * Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α)) := rfl

/-- Normalization prefactor $\frac{A(\beta)}{1 - \beta}\frac{1}{\Gamma(1 - \alpha)}$. -/
noncomputable def biOrderPrefactor (A : ℝ → ℝ) (α β : ℝ) : ℝ :=
  A β / (1 - β) / Real.Gamma (1 - α)

/-- Definitional unfolding of `biOrderPrefactor`. -/
lemma biOrderPrefactor_def (A : ℝ → ℝ) (α β : ℝ) :
    biOrderPrefactor A α β = A β / (1 - β) / Real.Gamma (1 - α) := rfl

/-- Full bi-order kernel with prefactor $A(\beta) / ((1 - \beta)\Gamma(1 - \alpha))$. -/
noncomputable def biOrderKernel (A : ℝ → ℝ) (α β y : ℝ) : ℝ :=
  biOrderPrefactor A α β * biOrderKernelBase α β y

/-- Definitional unfolding of `biOrderKernel`. -/
lemma biOrderKernel_def (A : ℝ → ℝ) (α β y : ℝ) :
    biOrderKernel A α β y = biOrderPrefactor A α β * biOrderKernelBase α β y := rfl

/-- For $\alpha \in \mathbb{R}$, $\beta \in (0, 1)$, and $y \ge 0$, the Mittag-Leffler factor in
`biOrderKernelBase` is strictly positive and bounded above by $1$. -/
theorem mittagLefflerOne_kernel_mem_Ioc {α β y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α)) ∈ Set.Ioc 0 1 := by
  have harg : 0 ≤ (β / (1 - β)) * y ^ (β + α) :=
    mul_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le) (Real.rpow_nonneg hy _)
  have hpos : 0 < Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α)) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hβ0 hβ1.le hβ1.le harg
  have hle : Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α)) ≤ 1 := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    simpa only [Real.Gamma_one, inv_one] using
      Real.mittagLeffler_neg_le_inv_Gamma hβ0 hβ1.le hβ1.le harg
  exact ⟨hpos, hle⟩

/-- Strict positivity of `biOrderKernelBase` on $(0, \infty)$ for $\alpha \in \mathbb{R}$ and
$\beta \in (0, 1)$. -/
theorem biOrderKernelBase_pos {α β y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    0 < biOrderKernelBase α β y := by
  rw [biOrderKernelBase_def]
  exact mul_pos (Real.rpow_pos_of_pos hy (-α)) (mittagLefflerOne_kernel_mem_Ioc hβ0 hβ1 hy.le).1

/-- Nonnegativity of `biOrderKernelBase` on $[0, \infty)$ for $\alpha \in \mathbb{R}$ and
$\beta \in (0, 1)$. -/
theorem biOrderKernelBase_nonneg {α β y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    0 ≤ biOrderKernelBase α β y := by
  rw [biOrderKernelBase_def]
  exact mul_nonneg (Real.rpow_nonneg hy (-α)) (mittagLefflerOne_kernel_mem_Ioc hβ0 hβ1 hy).1.le

/-- Pointwise power-law domination $k_{\alpha, \beta}(y) \le y^{-\alpha}$ on $[0, \infty)$ for
$\alpha \in \mathbb{R}$ and $\beta \in (0, 1)$. -/
theorem biOrderKernelBase_le_rpow {α β y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    biOrderKernelBase α β y ≤ y ^ (-α) := by
  rw [biOrderKernelBase_def]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hy (-α))
    (mittagLefflerOne_kernel_mem_Ioc hβ0 hβ1 hy).2

/-- Smoothness ($C^\infty$) of `biOrderKernelBase α β` on $(0, \infty)$ for
$\alpha \in \mathbb{R}$ and $\beta > 0$. -/
theorem contDiffOn_biOrderKernelBase_Ioi {α β : ℝ} (hβ0 : 0 < β) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (biOrderKernelBase α β) (Ioi 0) := by
  have hrpow₁ : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ ↦ y ^ (-α)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun y hy ↦ (mem_Ioi.mp hy).ne'
  have hrpow₂ : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y : ℝ ↦ y ^ (β + α)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun y hy ↦ (mem_Ioi.mp hy).ne'
  have hml : ContDiff ℝ (∞ : WithTop ℕ∞) (Real.mittagLefflerOne β) :=
    Real.contDiff_mittagLefflerOne hβ0
  have hcomp : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun y : ℝ ↦ Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α))) (Ioi 0) :=
    hml.comp_contDiffOn (contDiffOn_const.mul hrpow₂)
  have hmul : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun y : ℝ ↦ y ^ (-α) * Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α))) (Ioi 0) :=
    hrpow₁.mul hcomp
  exact hmul

/-- Continuity of `biOrderKernelBase α β` on $(0, \infty)$ for $\alpha \in \mathbb{R}$ and
$\beta > 0$. -/
theorem continuousOn_biOrderKernelBase_Ioi {α β : ℝ} (hβ0 : 0 < β) :
    ContinuousOn (biOrderKernelBase α β) (Ioi 0) :=
  (contDiffOn_biOrderKernelBase_Ioi hβ0).continuousOn

/-- Integrability of `biOrderKernelBase α β` on $(0, T)$ for $\alpha < 1$, $\beta \in (0, 1)$,
and any $T \in \mathbb{R}$. -/
theorem integrableOn_biOrderKernelBase_Ioo {α β T : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (biOrderKernelBase α β) (Ioo 0 T) := by
  by_cases hT : 0 < T
  · have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-α)) (Ioo 0 T) := by
      have hint := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := T)
        (r := -α) (by linarith : -1 < -α)
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hint
    refine hrpow.mono'
      ((continuousOn_biOrderKernelBase_Ioi hβ0).mono Ioo_subset_Ioi_self |>.aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_of_nonneg (biOrderKernelBase_nonneg hβ0 hβ1 hy.1.le)]
    exact biOrderKernelBase_le_rpow hβ0 hβ1 hy.1.le
  · push Not at hT
    rw [Ioo_eq_empty_of_le hT]
    exact integrableOn_empty

/-- Integrability of the reflected kernel $t \mapsto k_{\alpha, \beta}(x - t)$ on $(a, x)$ for
$\alpha < 1$, $\beta \in (0, 1)$, and $a, x \in \mathbb{R}$. -/
theorem integrableOn_biOrderKernelBase_sub_Ioo {α β a x : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun t : ℝ ↦ biOrderKernelBase α β (x - t)) (Ioo a x) := by
  by_cases hax : a < x
  · have h := integrableOn_biOrderKernelBase_Ioo (α := α) (β := β) (T := x - a) hα1 hβ0 hβ1
    have hcomp := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hax).le).mpr h
    have hsub : IntervalIntegrable (fun t : ℝ ↦ biOrderKernelBase α β (x - t)) volume a x := by
      simpa only [sub_zero, sub_sub_cancel] using (hcomp.comp_sub_left x).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp hsub
  · push Not at hax
    rw [Ioo_eq_empty_of_le hax]
    exact integrableOn_empty

/-- Exponentially damped half-line integrability of `biOrderKernelBase α β` on $(0, \infty)$ for
$\alpha < 1$, $\beta \in (0, 1)$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_biOrderKernelBase_Ioi {α β s : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * biOrderKernelBase α β y) (Ioi 0) := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  have hscale : IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * (s * y) ^ (1 - α - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 - α - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hpos)).congr_fun
      (fun y _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  have hrpow : IntegrableOn (fun y : ℝ ↦ Real.exp (-s * y) * y ^ (-α)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(1 - α - 1)))) (fun y hy ↦ ?_)
      measurableSet_Ioi
    have hs_c : s ^ (-(1 - α - 1)) * s ^ (1 - α - 1) = 1 := by
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    have hmul : (s * y) ^ (1 - α - 1) = s ^ (1 - α - 1) * y ^ (-α) := by
      rw [Real.mul_rpow hs.le (mem_Ioi.mp hy).le, show (1 - α - 1 : ℝ) = -α by ring]
    rw [hmul]
    linear_combination (Real.exp (-s * y) * y ^ (-α)) * hs_c
  refine hrpow.mono' ?_ ?_
  · exact ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_biOrderKernelBase_Ioi hβ0)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hnn : 0 ≤ Real.exp (-s * y) * biOrderKernelBase α β y :=
      mul_nonneg (Real.exp_pos _).le (biOrderKernelBase_nonneg hβ0 hβ1 (mem_Ioi.mp hy).le)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (biOrderKernelBase_le_rpow hβ0 hβ1 (mem_Ioi.mp hy).le)
      (Real.exp_pos _).le

/-- Upper bound $\int_{(0, y)} k_{\alpha, \beta}(u)\,\mathrm{d}u \le y^{1 - \alpha} / (1 - \alpha)$
for $\alpha < 1$, $\beta \in (0, 1)$, and $y \ge 0$. -/
theorem integral_Ioo_biOrderKernelBase_le {α β y : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    (∫ u in Ioo 0 y, biOrderKernelBase α β u) ≤ y ^ (1 - α) / (1 - α) := by
  have hint_k := integrableOn_biOrderKernelBase_Ioo (α := α) (β := β) (T := y) hα1 hβ0 hβ1
  have hint_r : IntegrableOn (fun u : ℝ ↦ u ^ (-α)) (Ioo 0 y) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := y)
        (r := -α) (by linarith : -1 < -α))
  have hmono : (∫ u in Ioo 0 y, biOrderKernelBase α β u) ≤ ∫ u in Ioo 0 y, u ^ (-α) :=
    setIntegral_mono_on hint_k hint_r measurableSet_Ioo fun u hu ↦
      biOrderKernelBase_le_rpow hβ0 hβ1 hu.1.le
  refine hmono.trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
    integral_rpow (Or.inl (by linarith : -1 < -α)), show -α + 1 = 1 - α by ring,
    Real.zero_rpow (sub_pos.mpr hα1).ne', sub_zero]

/-- Power-series antiderivative of `biOrderKernelBase α β` (convergent and equal to
$\int_{(0, y)} k_{\alpha, \beta}(u)\,\mathrm{d}u$ for $\alpha, \beta \in (0, 1)$ and $y \ge 0$):
$$\Phi_{\alpha, \beta}(y) = y^{1 - \alpha} \sum_{k=0}^\infty
\frac{\bigl(-\frac{\beta}{1 - \beta} y^{\beta + \alpha}\bigr)^k}
{\Gamma(\beta k + 1)\bigl((\beta + \alpha)k + 1 - \alpha\bigr)}.$$ -/
noncomputable def biOrderKernelAntideriv (α β y : ℝ) : ℝ :=
  y ^ (1 - α) * ∑' k : ℕ,
    (-(β / (1 - β)) * y ^ (β + α)) ^ k / (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α))

/-- Definitional unfolding of `biOrderKernelAntideriv`. -/
lemma biOrderKernelAntideriv_def (α β y : ℝ) :
    biOrderKernelAntideriv α β y = y ^ (1 - α) * ∑' k : ℕ,
      (-(β / (1 - β)) * y ^ (β + α)) ^ k /
        (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α)) := rfl

/-- At $y = 0$, `biOrderKernelAntideriv α β 0 = 0` for $\alpha < 1$. -/
@[simp, grind =]
theorem biOrderKernelAntideriv_zero {α : ℝ} (hα1 : α < 1) (β : ℝ) :
    biOrderKernelAntideriv α β 0 = 0 := by
  rw [biOrderKernelAntideriv_def, Real.zero_rpow (sub_pos.mpr hα1).ne', zero_mul]

private noncomputable def kernelSeriesTerm (α β : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ((-(β / (1 - β))) ^ k / Real.Gamma (β * k + 1)) * u ^ ((β + α) * k - α)

private lemma kernelSeriesTerm_eq_on {α β : ℝ} {u : ℝ} (hu : 0 < u) (k : ℕ) :
    kernelSeriesTerm α β k u =
      u ^ (-α) * ((-(β / (1 - β)) * u ^ (β + α)) ^ k / Real.Gamma (β * k + 1)) := by
  dsimp only [kernelSeriesTerm]
  rw [mul_pow, ← Real.rpow_natCast (u ^ (β + α)), ← Real.rpow_mul hu.le,
    show u ^ ((β + α) * (k : ℝ) - α) = u ^ (-α) * u ^ ((β + α) * (k : ℝ)) by
      rw [← Real.rpow_add hu]; congr 1; ring]
  ring

private lemma integrableOn_kernelSeriesTerm {α β y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (k : ℕ) (hy : 0 ≤ y) :
    IntegrableOn (kernelSeriesTerm α β k) (Ioo 0 y) := by
  have hexp : -1 < (β + α) * (k : ℝ) - α := by
    have hnonneg : 0 ≤ (β + α) * (k : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg k)
    linarith
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hy).mp
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := y) hexp)
  exact hint.const_mul _

private lemma integral_kernelSeriesTerm {α β y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (k : ℕ) (hy : 0 ≤ y) :
    (∫ u in Ioo 0 y, kernelSeriesTerm α β k u) =
      y ^ (1 - α) * ((-(β / (1 - β)) * y ^ (β + α)) ^ k /
        (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α))) := by
  have hpos : 0 < (β + α) * (k : ℝ) + 1 - α := by
    have hnonneg : 0 ≤ (β + α) * (k : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg k)
    linarith
  have hexp : -1 < (β + α) * (k : ℝ) - α := by linarith
  dsimp only [kernelSeriesTerm]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
    integral_rpow (Or.inl hexp), show (β + α) * (k : ℝ) - α + 1 = (β + α) * k + 1 - α by ring,
    Real.zero_rpow hpos.ne', sub_zero]
  rcases hy.eq_or_lt with rfl | hypos
  · simp [Real.zero_rpow (sub_pos.mpr hα1).ne', Real.zero_rpow hpos.ne']
  · rw [mul_pow, ← Real.rpow_natCast (y ^ (β + α)), ← Real.rpow_mul hypos.le,
      show y ^ ((β + α) * (k : ℝ) + 1 - α) = y ^ (1 - α) * y ^ ((β + α) * (k : ℝ)) by
        rw [← Real.rpow_add hypos]; congr 1; ring]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < β * k + 1)).ne', hpos.ne']

/-- Exact integral formula $\int_{(0, y)} k_{\alpha, \beta}(u)\,\mathrm{d}u =
\Phi_{\alpha, \beta}(y)$ for $\alpha, \beta \in (0, 1)$ and $y \ge 0$. -/
theorem integral_Ioo_biOrderKernelBase_eq_antideriv {α β y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    (∫ u in Ioo 0 y, biOrderKernelBase α β u) = biOrderKernelAntideriv α β y := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 y)
  let F : ℕ → ℝ → ℝ := kernelSeriesTerm α β
  have hF_int : ∀ k : ℕ, Integrable (F k) μ :=
    fun k ↦ integrableOn_kernelSeriesTerm hα0 hα1 hβ0 k hy
  have hsum_norm : Summable fun k : ℕ ↦ ∫ u, ‖F k u‖ ∂μ := by
    have hml : Summable fun k : ℕ ↦
        ‖((β / (1 - β)) * y ^ (β + α)) ^ k / Real.Gamma (β * k + 1)‖ := by
      refine (Complex.summable_norm_mittagLeffler_term (α := (β : ℂ))
        (by simpa using hβ0) 1 (((β / (1 - β)) * y ^ (β + α) : ℝ) : ℂ)).congr fun k ↦ ?_
      have hG : ((Real.Gamma (β * k + 1) : ℝ) : ℂ) = Complex.Gamma ((β : ℂ) * k + 1) := by
        rw [← Complex.Gamma_ofReal]; push_cast; rfl
      rw [← Complex.norm_real]
      congr 1
      rw [Complex.ofReal_div, Complex.ofReal_pow, hG]
    have hmul : Summable fun k : ℕ ↦ (y ^ (1 - α) / (1 - α)) *
        ‖(((β / (1 - β)) * y ^ (β + α)) ^ k / Real.Gamma (β * k + 1))‖ := hml.mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hmul
    have heq_abs : (∫ u, ‖F k u‖ ∂μ) = (β / (1 - β)) ^ k / Real.Gamma (β * k + 1) *
        ∫ u in Ioo 0 y, u ^ ((β + α) * k - α) := by
      have hposG : 0 < Real.Gamma (β * k + 1) := Real.Gamma_pos_of_pos (by positivity)
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [F, kernelSeriesTerm]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le), abs_of_pos hposG,
        abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    rw [heq_abs]
    have hpos_int : (∫ u in Ioo 0 y, u ^ ((β + α) * k - α)) =
        y ^ ((β + α) * k + 1 - α) / ((β + α) * k + 1 - α) := by
      have hpos : 0 < (β + α) * (k : ℝ) + 1 - α := by
        have hnonneg : 0 ≤ (β + α) * (k : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg k)
        linarith
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy,
        integral_rpow (Or.inl (by linarith)), show (β + α) * (k : ℝ) - α + 1 =
          (β + α) * k + 1 - α by ring, Real.zero_rpow hpos.ne', sub_zero]
    rw [hpos_int]
    rcases hy.eq_or_lt with rfl | hypos
    · have hpos : 0 < (β + α) * (k : ℝ) + 1 - α := by
        have hnonneg : 0 ≤ (β + α) * (k : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg k)
        linarith
      simp [Real.zero_rpow hpos.ne', Real.zero_rpow (sub_pos.mpr hα1).ne']
    · have hden_le : 1 - α ≤ (β + α) * (k : ℝ) + 1 - α := by
        have hnonneg : 0 ≤ (β + α) * (k : ℝ) := mul_nonneg (by positivity) (Nat.cast_nonneg k)
        linarith
      have hden_pos : 0 < 1 - α := sub_pos.mpr hα1
      have hpow_eq : y ^ ((β + α) * (k : ℝ) + 1 - α) = y ^ (1 - α) * (y ^ (β + α)) ^ k := by
        rw [← Real.rpow_natCast (y ^ (β + α)), ← Real.rpow_mul hypos.le, ← Real.rpow_add hypos]
        congr 1; ring
      have hnorm_eq : ‖((β / (1 - β)) * y ^ (β + α)) ^ k / Real.Gamma (β * k + 1)‖ =
          ((β / (1 - β)) ^ k * (y ^ (β + α)) ^ k) / Real.Gamma (β * k + 1) := by
        have hnn : 0 ≤ ((β / (1 - β)) * y ^ (β + α)) ^ k / Real.Gamma (β * k + 1) :=
          div_nonneg (pow_nonneg (mul_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le)
            (Real.rpow_nonneg hypos.le _)) k) (Real.Gamma_pos_of_pos (by positivity)).le
        rw [Real.norm_of_nonneg hnn, mul_pow]
      rw [hpow_eq, hnorm_eq]
      calc (β / (1 - β)) ^ k / Real.Gamma (β * k + 1) *
              (y ^ (1 - α) * (y ^ (β + α)) ^ k / ((β + α) * (k : ℝ) + 1 - α))
          ≤ (β / (1 - β)) ^ k / Real.Gamma (β * k + 1) *
              (y ^ (1 - α) * (y ^ (β + α)) ^ k / (1 - α)) := by gcongr
        _ = (y ^ (1 - α) / (1 - α)) *
              (((β / (1 - β)) ^ k * (y ^ (β + α)) ^ k) / Real.Gamma (β * k + 1)) := by ring
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : (∫ u in Ioo 0 y, biOrderKernelBase α β u) = ∫ u, (∑' k : ℕ, F k u) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [biOrderKernelBase_def, Real.mittagLefflerOne_def,
      ← (Real.hasSum_mittagLeffler hβ0 1 (-(β / (1 - β)) * u ^ (β + α))).tsum_eq,
      ← tsum_mul_left]
    congr 1; ext k
    exact (kernelSeriesTerm_eq_on hu.1 k).symm
  have hsum_res : HasSum (fun k : ℕ ↦ (-(β / (1 - β)) * y ^ (β + α)) ^ k /
      (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α)))
      (∑' k : ℕ, (-(β / (1 - β)) * y ^ (β + α)) ^ k /
        (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α))) := by
    have hs_int : Summable fun k : ℕ ↦ ∫ u, F k u ∂μ := htsum.summable
    rcases hy.eq_or_lt with rfl | hypos
    · have h0 : ∀ k : ℕ, (-(β / (1 - β)) * (0 : ℝ) ^ (β + α)) ^ k /
          (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α)) =
          if k = 0 then (1 - α)⁻¹ else 0 := fun k ↦ by
        rcases k with _ | k
        · simp [Real.zero_rpow (by positivity : β + α ≠ 0)]
        · simp [Real.zero_rpow (by positivity : β + α ≠ 0)]
      simp_rw [h0]
      exact (summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ by
        simp [Finset.notMem_singleton.mp hk]).hasSum
    · have hy_ne : y ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hypos (1 - α)).ne'
      have hs_div : Summable fun k : ℕ ↦ (y ^ (1 - α))⁻¹ * ∫ u, F k u ∂μ :=
        hs_int.mul_left _
      refine (hs_div.congr fun k ↦ ?_).hasSum
      rw [show (∫ u, F k u ∂μ) = ∫ u in Ioo 0 y, kernelSeriesTerm α β k u from rfl,
        integral_kernelSeriesTerm hα0 hα1 hβ0 k hy, ← mul_assoc, inv_mul_cancel₀ hy_ne, one_mul]
  have heq_sum : (fun k : ℕ ↦ ∫ u, F k u ∂μ) = fun k : ℕ ↦ y ^ (1 - α) *
      ((-(β / (1 - β)) * y ^ (β + α)) ^ k /
        (Real.Gamma (β * k + 1) * ((β + α) * k + 1 - α))) :=
    funext fun k ↦ integral_kernelSeriesTerm hα0 hα1 hβ0 k hy
  rw [heq_sum] at htsum
  rw [hint_eq, htsum.unique (hsum_res.mul_left (y ^ (1 - α))), biOrderKernelAntideriv_def]

/-- Strict positivity of `biOrderKernelAntideriv α β y` for $\alpha, \beta \in (0, 1)$ and
$y > 0$. -/
theorem biOrderKernelAntideriv_pos {α β y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    0 < biOrderKernelAntideriv α β y := by
  rw [← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hy.le,
    setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦
        biOrderKernelBase_nonneg hβ0 hβ1 hu.1.le)
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)]
  have hvol : 0 < volume (Ioo (0 : ℝ) y) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)
  exact hvol.trans_le (measure_mono fun u hu ↦ ⟨(biOrderKernelBase_pos hβ0 hβ1 hu.1).ne', hu⟩)

/-- Strict monotonicity of `biOrderKernelAntideriv α β` on $[0, \infty)$ for
$\alpha, \beta \in (0, 1)$. -/
theorem strictMonoOn_biOrderKernelAntideriv {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictMonoOn (biOrderKernelAntideriv α β) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hy₁,
    ← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hy₂,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy₁, ← intervalIntegral.integral_of_le hy₂]
  have hint1 : IntervalIntegrable (biOrderKernelBase α β) volume 0 y₁ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy₁).mpr
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  have hint2 : IntervalIntegrable (biOrderKernelBase α β) volume y₁ y₂ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
      ((integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1).mono_set (Ioo_subset_Ioo hy₁ le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, lt_add_iff_pos_right,
    intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦
      biOrderKernelBase_nonneg hβ0 hβ1 (hy₁.trans hu.1.le))
    ((integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1).mono_set (Ioo_subset_Ioo hy₁ le_rfl))]
  have hvol : 0 < volume (Ioo y₁ y₂) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  exact hvol.trans_le
    (measure_mono fun u hu ↦ ⟨(biOrderKernelBase_pos hβ0 hβ1 (hy₁.trans_lt hu.1)).ne', hu⟩)

/-! ### Definitions 1–6: Left-Sided, Right-Sided, and Half-Line Bi-Order Operators -/

/-- Higher-order left-sided Caputo-type ($AC$) bi-order fractional derivative of integer order
$n \in \mathbb{N}$:
$$({}_a^{AC} D_x^{\alpha, \beta} f)(x) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \int_a^x \frac{\mathrm{d}^n f(t)}{\mathrm{d}t^n}
(x - t)^{1 - \alpha - n}
E_\beta\!\left(-\frac{\beta}{1 - \beta}(x - t)^{\beta + \alpha}\right)\mathrm{d}t.$$ -/
noncomputable def biOrderCaputoOrder (n : ℕ) (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ t in Ioo a x, iteratedDeriv n f t *
    (x - t) ^ (1 - α - (n : ℝ)) *
      Real.mittagLefflerOne β (-(β / (1 - β)) * (x - t) ^ (β + α))

/-- Definitional unfolding of `biOrderCaputoOrder`. -/
lemma biOrderCaputoOrder_def (n : ℕ) (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderCaputoOrder n A α β a f x = biOrderPrefactor A α β *
      ∫ t in Ioo a x, iteratedDeriv n f t * (x - t) ^ (1 - α - (n : ℝ)) *
        Real.mittagLefflerOne β (-(β / (1 - β)) * (x - t) ^ (β + α)) := rfl

/-- Left-sided Caputo-type ($AC$) bi-order fractional derivative ($n = 1$ order operator):
$$({}_a^{AC} D_x^{\alpha, \beta} f)(x) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \int_a^x f'(t)\,k_{\alpha, \beta}(x - t)\,\mathrm{d}t.$$ -/
noncomputable def biOrderCaputo (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ t in Ioo a x, deriv f t * biOrderKernelBase α β (x - t)

/-- Definitional unfolding of `biOrderCaputo`. -/
lemma biOrderCaputo_def (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderCaputo A α β a f x =
      biOrderPrefactor A α β * ∫ t in Ioo a x, deriv f t * biOrderKernelBase α β (x - t) := rfl

/-- At $n = 1$, `biOrderCaputoOrder` coincides with `biOrderCaputo`. -/
@[simp, grind =]
theorem biOrderCaputoOrder_one (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderCaputoOrder 1 A α β a f x = biOrderCaputo A α β a f x := by
  rw [biOrderCaputoOrder_def, biOrderCaputo_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [iteratedDeriv_one, Nat.cast_one, biOrderKernelBase_def, show 1 - α - 1 = -α by ring,
    mul_assoc]

/-- Higher-order left-sided Riemann–Liouville-type ($AR$) bi-order fractional derivative of
integer order $n \in \mathbb{N}$:
$$({}_a^{AR} D_x^{\alpha, \beta} f)(x) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \frac{\mathrm{d}^n}{\mathrm{d}x^n}
\int_a^x f(t)(x - t)^{1 - \alpha - n}
E_\beta\!\left(-\frac{\beta}{1 - \beta}(x - t)^{\beta + \alpha}\right)\mathrm{d}t.$$ -/
noncomputable def biOrderRLOrder (n : ℕ) (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * iteratedDeriv n (fun y : ℝ ↦ ∫ t in Ioo a y, f t *
    (y - t) ^ (1 - α - (n : ℝ)) *
      Real.mittagLefflerOne β (-(β / (1 - β)) * (y - t) ^ (β + α))) x

/-- Definitional unfolding of `biOrderRLOrder`. -/
lemma biOrderRLOrder_def (n : ℕ) (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRLOrder n A α β a f x = biOrderPrefactor A α β *
      iteratedDeriv n (fun y : ℝ ↦ ∫ t in Ioo a y, f t * (y - t) ^ (1 - α - (n : ℝ)) *
        Real.mittagLefflerOne β (-(β / (1 - β)) * (y - t) ^ (β + α))) x := rfl

/-- Left-sided Riemann–Liouville-type ($AR$) bi-order fractional derivative ($n = 1$ order
operator):
$$({}_a^{AR} D_x^{\alpha, \beta} f)(x) = \frac{A(\beta)}{1 - \beta}
\frac{1}{\Gamma(1 - \alpha)} \frac{\mathrm{d}}{\mathrm{d}x}
\int_a^x f(t)\,k_{\alpha, \beta}(x - t)\,\mathrm{d}t.$$ -/
noncomputable def biOrderRL (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * deriv (fun y : ℝ ↦ ∫ t in Ioo a y, f t * biOrderKernelBase α β (y - t)) x

/-- Definitional unfolding of `biOrderRL`. -/
lemma biOrderRL_def (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRL A α β a f x = biOrderPrefactor A α β *
      deriv (fun y : ℝ ↦ ∫ t in Ioo a y, f t * biOrderKernelBase α β (y - t)) x := rfl

/-- At $n = 1$, `biOrderRLOrder` coincides with `biOrderRL`. -/
@[simp, grind =]
theorem biOrderRLOrder_one (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRLOrder 1 A α β a f x = biOrderRL A α β a f x := by
  rw [biOrderRLOrder_def, biOrderRL_def, iteratedDeriv_one]
  congr 2; ext y
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [Nat.cast_one, biOrderKernelBase_def, show 1 - α - 1 = -α by ring, mul_assoc]

/-- Right-sided Riemann–Liouville-type ($AR$) bi-order fractional derivative on $[x, \infty)$ of
integer order $n \in \mathbb{N}$ (with positive kernel argument $t - x$). -/
noncomputable def biOrderRightRL (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * iteratedDeriv n (fun y : ℝ ↦ ∫ t in Ioi y, f t *
    (t - y) ^ (1 - α - (n : ℝ)) *
      Real.mittagLefflerOne β (-(β / (1 - β)) * (t - y) ^ (β + α))) x

/-- Definitional unfolding of `biOrderRightRL`. -/
lemma biOrderRightRL_def (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRightRL n A α β f x = biOrderPrefactor A α β *
      iteratedDeriv n (fun y : ℝ ↦ ∫ t in Ioi y, f t * (t - y) ^ (1 - α - (n : ℝ)) *
        Real.mittagLefflerOne β (-(β / (1 - β)) * (t - y) ^ (β + α))) x := rfl

/-- Right-sided Riemann–Liouville-type ($AR$) bi-order fractional derivative on $[x, \infty)$ for
$n = 1$. -/
noncomputable def biOrderRightRLOne (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * deriv (fun y : ℝ ↦ ∫ t in Ioi y, f t * biOrderKernelBase α β (t - y)) x

/-- Definitional unfolding of `biOrderRightRLOne`. -/
lemma biOrderRightRLOne_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRightRLOne A α β f x =
      biOrderPrefactor A α β *
        deriv (fun y : ℝ ↦ ∫ t in Ioi y, f t * biOrderKernelBase α β (t - y)) x := rfl

/-- At $n = 1$, `biOrderRightRL` coincides with `biOrderRightRLOne`. -/
@[simp, grind =]
theorem biOrderRightRL_one (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRightRL 1 A α β f x = biOrderRightRLOne A α β f x := by
  rw [biOrderRightRL_def, biOrderRightRLOne_def, iteratedDeriv_one]
  congr 2; ext y
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Nat.cast_one, biOrderKernelBase_def, show 1 - α - 1 = -α by ring, mul_assoc]

/-- Right-sided Caputo-type ($AC$) bi-order fractional derivative on $[x, \infty)$ of integer
order $n \in \mathbb{N}$ (with positive kernel argument $t - x$). -/
noncomputable def biOrderRightCaputo (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ t in Ioi x, iteratedDeriv n f t *
    (t - x) ^ (1 - α - (n : ℝ)) *
      Real.mittagLefflerOne β (-(β / (1 - β)) * (t - x) ^ (β + α))

/-- Definitional unfolding of `biOrderRightCaputo`. -/
lemma biOrderRightCaputo_def (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRightCaputo n A α β f x = biOrderPrefactor A α β *
      ∫ t in Ioi x, iteratedDeriv n f t * (t - x) ^ (1 - α - (n : ℝ)) *
        Real.mittagLefflerOne β (-(β / (1 - β)) * (t - x) ^ (β + α)) := rfl

/-- Right-sided Caputo-type ($AC$) bi-order fractional derivative on $[x, \infty)$ for $n = 1$. -/
noncomputable def biOrderRightCaputoOne (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ t in Ioi x, deriv f t * biOrderKernelBase α β (t - x)

/-- Definitional unfolding of `biOrderRightCaputoOne`. -/
lemma biOrderRightCaputoOne_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRightCaputoOne A α β f x =
      biOrderPrefactor A α β * ∫ t in Ioi x, deriv f t * biOrderKernelBase α β (t - x) := rfl

/-- At $n = 1$, `biOrderRightCaputo` coincides with `biOrderRightCaputoOne`. -/
@[simp, grind =]
theorem biOrderRightCaputo_one (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderRightCaputo 1 A α β f x = biOrderRightCaputoOne A α β f x := by
  rw [biOrderRightCaputo_def, biOrderRightCaputoOne_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [iteratedDeriv_one, Nat.cast_one, biOrderKernelBase_def, show 1 - α - 1 = -α by ring,
    mul_assoc]

/-- Whole-half-line ($-\infty < t < x$) Riemann–Liouville-type ($AR$) bi-order fractional
derivative of integer order $n \in \mathbb{N}$. -/
noncomputable def biOrderWeylRL (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * iteratedDeriv n (fun y : ℝ ↦ ∫ t in Iio y, f t *
    (y - t) ^ (1 - α - (n : ℝ)) *
      Real.mittagLefflerOne β (-(β / (1 - β)) * (y - t) ^ (β + α))) x

/-- Definitional unfolding of `biOrderWeylRL`. -/
lemma biOrderWeylRL_def (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderWeylRL n A α β f x = biOrderPrefactor A α β *
      iteratedDeriv n (fun y : ℝ ↦ ∫ t in Iio y, f t * (y - t) ^ (1 - α - (n : ℝ)) *
        Real.mittagLefflerOne β (-(β / (1 - β)) * (y - t) ^ (β + α))) x := rfl

/-- Whole-half-line ($-\infty < t < x$) Riemann–Liouville-type ($AR$) bi-order fractional
derivative for $n = 1$. -/
noncomputable def biOrderWeylRLOne (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * deriv (fun y : ℝ ↦ ∫ t in Iio y, f t * biOrderKernelBase α β (y - t)) x

/-- Definitional unfolding of `biOrderWeylRLOne`. -/
lemma biOrderWeylRLOne_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderWeylRLOne A α β f x =
      biOrderPrefactor A α β *
        deriv (fun y : ℝ ↦ ∫ t in Iio y, f t * biOrderKernelBase α β (y - t)) x := rfl

/-- At $n = 1$, `biOrderWeylRL` coincides with `biOrderWeylRLOne`. -/
@[simp, grind =]
theorem biOrderWeylRL_one (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderWeylRL 1 A α β f x = biOrderWeylRLOne A α β f x := by
  rw [biOrderWeylRL_def, biOrderWeylRLOne_def, iteratedDeriv_one]
  congr 2; ext y
  refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
  rw [Nat.cast_one, biOrderKernelBase_def, show 1 - α - 1 = -α by ring, mul_assoc]

/-- Whole-half-line ($-\infty < t < x$) Caputo-type ($AC$) bi-order fractional derivative of
integer order $n \in \mathbb{N}$. -/
noncomputable def biOrderWeylCaputo (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ t in Iio x, iteratedDeriv n f t *
    (x - t) ^ (1 - α - (n : ℝ)) *
      Real.mittagLefflerOne β (-(β / (1 - β)) * (x - t) ^ (β + α))

/-- Definitional unfolding of `biOrderWeylCaputo`. -/
lemma biOrderWeylCaputo_def (n : ℕ) (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderWeylCaputo n A α β f x = biOrderPrefactor A α β *
      ∫ t in Iio x, iteratedDeriv n f t * (x - t) ^ (1 - α - (n : ℝ)) *
        Real.mittagLefflerOne β (-(β / (1 - β)) * (x - t) ^ (β + α)) := rfl

/-- Whole-half-line ($-\infty < t < x$) Caputo-type ($AC$) bi-order fractional derivative for
$n = 1$. -/
noncomputable def biOrderWeylCaputoOne (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  biOrderPrefactor A α β * ∫ t in Iio x, deriv f t * biOrderKernelBase α β (x - t)

/-- Definitional unfolding of `biOrderWeylCaputoOne`. -/
lemma biOrderWeylCaputoOne_def (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderWeylCaputoOne A α β f x =
      biOrderPrefactor A α β * ∫ t in Iio x, deriv f t * biOrderKernelBase α β (x - t) := rfl

/-- At $n = 1$, `biOrderWeylCaputo` coincides with `biOrderWeylCaputoOne`. -/
@[simp, grind =]
theorem biOrderWeylCaputo_one (A : ℝ → ℝ) (α β : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderWeylCaputo 1 A α β f x = biOrderWeylCaputoOne A α β f x := by
  rw [biOrderWeylCaputo_def, biOrderWeylCaputoOne_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
  rw [iteratedDeriv_one, Nat.cast_one, biOrderKernelBase_def, show 1 - α - 1 = -α by ring,
    mul_assoc]

/-! ### Algebraic API, Integrability, and Higher-Order Singularity Counterexample -/

/-- Whenever $x \le a$, `biOrderCaputo A α β a f x = 0`. -/
@[grind =]
theorem biOrderCaputo_of_le (A : ℝ → ℝ) (α β : ℝ) {a x : ℝ} (h : x ≤ a) (f : ℝ → ℝ) :
    biOrderCaputo A α β a f x = 0 := by
  rw [biOrderCaputo_def, Ioo_eq_empty_of_le h, setIntegral_empty, mul_zero]

/-- At the basepoint $x = a$, `biOrderCaputo A α β a f a = 0`. -/
@[simp, grind =]
theorem biOrderCaputo_same (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) :
    biOrderCaputo A α β a f a = 0 :=
  biOrderCaputo_of_le A α β le_rfl f

/-- The zero function has vanishing `biOrderCaputo`. -/
@[simp, grind =]
theorem biOrderCaputo_zero (A : ℝ → ℝ) (α β a x : ℝ) :
    biOrderCaputo A α β a 0 x = 0 := by
  rw [biOrderCaputo_def]
  have h0 : deriv (0 : ℝ → ℝ) = 0 := by ext t; exact deriv_const t (0 : ℝ)
  simp [h0]

/-- Constant functions have vanishing `biOrderCaputo`. -/
@[simp]
theorem biOrderCaputo_const (A : ℝ → ℝ) (α β a c x : ℝ) :
    biOrderCaputo A α β a (fun _ ↦ c) x = 0 := by
  rw [biOrderCaputo_def]
  simp only [deriv_const', zero_mul, integral_zero, mul_zero]

/-- Negation commutes with `biOrderCaputo`. -/
@[simp, grind =]
theorem biOrderCaputo_neg (A : ℝ → ℝ) (α β a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderCaputo A α β a (-f) x = -biOrderCaputo A α β a f x := by
  rw [biOrderCaputo_def, biOrderCaputo_def]
  have hneg : ∀ t : ℝ, deriv (-f) t = -deriv f t := fun t ↦ deriv.neg
  simp only [hneg, neg_mul, integral_neg, mul_neg]

/-- Scalar multiplication commutes with `biOrderCaputo`. -/
@[simp, grind =]
theorem biOrderCaputo_const_smul (A : ℝ → ℝ) (α β a c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    biOrderCaputo A α β a (c • f) x = c * biOrderCaputo A α β a f x := by
  rw [biOrderCaputo_def, biOrderCaputo_def]
  have hsmul : ∀ t : ℝ, deriv (c • f) t = c * deriv f t := fun t ↦ by
    change deriv (fun y ↦ c * f y) t = c * deriv f t
    exact deriv_const_mul_field c
  simp_rw [hsmul, mul_assoc]
  rw [integral_const_mul]
  ring

/-- Integrability of the `biOrderCaputo` integrand on $(a, x)$ for $\alpha < 1$ and
$\beta \in (0, 1)$ when $f'$ is continuous on $[a, x]$. -/
theorem integrableOn_biOrderCaputo_of_continuousOn_deriv {α β a x : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f : ℝ → ℝ}
    (hf_deriv : ContinuousOn (deriv f) (Icc a x)) :
    IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x - t)) (Ioo a x) := by
  by_cases hax : a < x
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_deriv
    have hk := integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := a) (x := x)
      hα1 hβ0 hβ1
    refine (hk.const_mul (max M 0)).mono' ?_ ?_
    · exact ((hf_deriv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        (((continuousOn_biOrderKernelBase_Ioi hβ0).comp
          (continuousOn_const.sub continuousOn_id)
          fun t (ht : t ∈ Ioo a x) ↦ sub_pos.mpr ht.2).aestronglyMeasurable
          measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul,
        Real.norm_of_nonneg (biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr ht.2).le)]
      exact mul_le_mul_of_nonneg_right
        ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0))
        (biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr ht.2).le)
  · push Not at hax
    rw [Ioo_eq_empty_of_le hax]
    exact integrableOn_empty

/-- Integrability of the `biOrderRL` convolution integrand on $(a, x)$ for $\alpha < 1$ and
$\beta \in (0, 1)$ when $f$ is continuous on $[a, x]$. -/
theorem integrableOn_biOrderRL_of_continuousOn {α β a x : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a x)) :
    IntegrableOn (fun t : ℝ ↦ f t * biOrderKernelBase α β (x - t)) (Ioo a x) := by
  by_cases hax : a < x
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    have hk := integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := a) (x := x)
      hα1 hβ0 hβ1
    refine (hk.const_mul (max M 0)).mono' ?_ ?_
    · exact ((hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        (((continuousOn_biOrderKernelBase_Ioi hβ0).comp
          (continuousOn_const.sub continuousOn_id)
          fun t (ht : t ∈ Ioo a x) ↦ sub_pos.mpr ht.2).aestronglyMeasurable
          measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul,
        Real.norm_of_nonneg (biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr ht.2).le)]
      exact mul_le_mul_of_nonneg_right
        ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0))
        (biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr ht.2).le)
  · push Not at hax
    rw [Ioo_eq_empty_of_le hax]
    exact integrableOn_empty

/-- Additivity of `biOrderCaputo` for $\alpha < 1$, $\beta \in (0, 1)$, and functions
differentiable on $(a, x)$ with continuous derivatives on $[a, x]$. -/
theorem biOrderCaputo_add {A : ℝ → ℝ} {α β a x : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f g : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc a x))
    (hg_deriv : ContinuousOn (deriv g) (Icc a x)) :
    biOrderCaputo A α β a (f + g) x =
      biOrderCaputo A α β a f x + biOrderCaputo A α β a g x := by
  rw [biOrderCaputo_def, biOrderCaputo_def, biOrderCaputo_def, ← mul_add]
  congr 1
  have hcongr : EqOn (fun t ↦ deriv (f + g) t * biOrderKernelBase α β (x - t))
      (fun t ↦ deriv f t * biOrderKernelBase α β (x - t) +
        deriv g t * biOrderKernelBase α β (x - t)) (Ioo a x) := fun t ht ↦ by
    dsimp only
    rw [deriv_add (hf_diff t ht) (hg_diff t ht), add_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_add (integrableOn_biOrderCaputo_of_continuousOn_deriv hα1 hβ0 hβ1 hf_deriv)
      (integrableOn_biOrderCaputo_of_continuousOn_deriv hα1 hβ0 hβ1 hg_deriv)]

/-- Linearity difference rule for `biOrderCaputo` for $\alpha < 1$, $\beta \in (0, 1)$, and
functions differentiable on $(a, x)$ with continuous derivatives on $[a, x]$. -/
theorem biOrderCaputo_sub {A : ℝ → ℝ} {α β a x : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f g : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo a x, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc a x))
    (hg_deriv : ContinuousOn (deriv g) (Icc a x)) :
    biOrderCaputo A α β a (f - g) x =
      biOrderCaputo A α β a f x - biOrderCaputo A α β a g x := by
  rw [sub_eq_add_neg, biOrderCaputo_add hα1 hβ0 hβ1 hf_diff (fun t ht ↦ (hg_diff t ht).neg)
    hf_deriv (by
      refine hg_deriv.neg.congr fun t _ ↦ ?_
      change deriv (-g) t = -deriv g t
      exact deriv.neg), biOrderCaputo_neg, ← sub_eq_add_neg]

/-- Evaluation witness: for $\alpha, \beta \in (0, 1)$ and $x \ge a$, the left-sided Caputo
bi-order derivative of $f(t) = t$ evaluates explicitly to
$({}_a^{AC} D_x^{\alpha, \beta} \mathrm{id})(x) =
\frac{A(\beta)}{(1 - \beta)\Gamma(1 - \alpha)} \Phi_{\alpha, \beta}(x - a)$. -/
theorem biOrderCaputo_id_eq (A : ℝ → ℝ) {α β a x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hax : a ≤ x) :
    biOrderCaputo A α β a id x =
      biOrderPrefactor A α β * biOrderKernelAntideriv α β (x - a) := by
  rw [biOrderCaputo_def]
  congr 1
  have h1 : (∫ t in Ioo a x, deriv id t * biOrderKernelBase α β (x - t)) =
      ∫ t in Ioo a x, biOrderKernelBase α β (x - t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp
  rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
    intervalIntegral.integral_comp_sub_left (biOrderKernelBase α β) x, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hax), integral_Ioc_eq_integral_Ioo,
    integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 (sub_nonneg.mpr hax)]

private lemma not_integrableOn_two_sq_kernel :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (1 - (3 / 2 : ℝ) - (2 : ℕ)) *
      Real.mittagLefflerOne (1 / 2) (-((1 / 2 : ℝ) / (1 - 1 / 2)) *
        (1 - t) ^ ((1 / 2 : ℝ) + 3 / 2))) (Ioo 0 1) := by
  intro hint
  have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-1 : ℝ)) (Ioo (1 / 2 : ℝ) 1) := by
    let c : ℝ := Real.mittagLefflerOne (1 / 2) (-((1 / 2 : ℝ) ^ 2))
    have hc : 0 < c := by
      rw [show c = Real.mittagLeffler (1 / 2) 1 (-((1 / 2 : ℝ) ^ 2)) from
        Real.mittagLefflerOne_def _ _]
      exact Real.mittagLeffler_neg_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
    have hmono := hint.mono_set (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl)
    refine ((hmono.const_mul c⁻¹).mono'
      ((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp ht).2.ne')).aestronglyMeasurable
        measurableSet_Ioo) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_lt : 1 - t < 1 / 2 := by linarith [ht.1]
    have hrpow_le : (1 - t) ^ (-1 : ℝ) ≤ (1 - t) ^ (-5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1t_pos (by linarith) (by norm_num)
    have harg_eq : -((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 - t) ^ ((1 / 2 : ℝ) + 3 / 2) =
        -((1 - t) ^ 2) := by
      rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
        show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    have hml_ge : c ≤ Real.mittagLefflerOne (1 / 2)
        (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 - t) ^ ((1 / 2 : ℝ) + 3 / 2)) := by
      rw [harg_eq, show c = Real.mittagLeffler (1 / 2) 1 (-((1 / 2 : ℝ) ^ 2)) from
        Real.mittagLefflerOne_def _ _, Real.mittagLefflerOne_def]
      refine Real.antitoneOn_mittagLeffler_neg (by norm_num) (by norm_num) (by norm_num)
        (mem_Ici.mpr (pow_nonneg h1t_pos.le 2)) (mem_Ici.mpr (by positivity)) ?_
      nlinarith [h1t_pos, h1t_lt]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1t_pos.le _), le_inv_mul_iff₀ hc]
    calc c * (1 - t) ^ (-1 : ℝ)
        = (1 - t) ^ (-1 : ℝ) * c := mul_comm _ _
      _ ≤ (1 - t) ^ (-5 / 2 : ℝ) * c := mul_le_mul_of_nonneg_right hrpow_le hc.le
      _ ≤ (1 - t) ^ (1 - (3 / 2 : ℝ) - (2 : ℕ)) * Real.mittagLefflerOne (1 / 2)
            (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 - t) ^ ((1 / 2 : ℝ) + 3 / 2)) := by
          rw [show (1 - (3 / 2 : ℝ) - (2 : ℕ) : ℝ) = -5 / 2 by norm_num]
          exact mul_le_mul_of_nonneg_left hml_ge (Real.rpow_nonneg h1t_pos.le _)
  have hint_inv : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo 0 (1 / 2 : ℝ)) := by
    have hint_sub' := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).mpr hint_sub
    have hcomp : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 : ℝ)) volume 0 (1 / 2) := by
      simpa only [sub_self, sub_sub_cancel, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
        (hint_sub'.comp_sub_left 1).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      hcomp).congr_fun (fun u _ ↦ Real.rpow_neg_one u) measurableSet_Ioo
  exact (intervalIntegrable_inv_iff.not.mpr (by simp))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hint_inv)

/-- Higher-order singularity counterexample at $n = 2$: with kernel exponent $1 - \alpha - n$
and $n - 1 < \alpha < n$, taking $n = 2$, $\alpha = 3 / 2$, $\beta = 1 / 2$, and $f(t) = t^2$
gives a non-integrable `biOrderCaputoOrder 2` integrand on $(0, 1)$. -/
theorem not_integrableOn_biOrderCaputoOrder_two_sq :
    ¬ IntegrableOn (fun t : ℝ ↦ iteratedDeriv 2 (fun u : ℝ ↦ u ^ 2) t *
      (1 - t) ^ (1 - (3 / 2 : ℝ) - (2 : ℕ)) *
      Real.mittagLefflerOne (1 / 2) (-((1 / 2 : ℝ) / (1 - 1 / 2)) *
        (1 - t) ^ ((1 / 2 : ℝ) + 3 / 2))) (Ioo 0 1) := by
  intro hint
  apply not_integrableOn_two_sq_kernel
  refine IntegrableOn.congr_fun (hint.const_mul (2⁻¹ : ℝ)) (fun t _ ↦ ?_) measurableSet_Ioo
  have hd2 : iteratedDeriv 2 (fun u : ℝ ↦ u ^ 2) t = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u by ext u; simp]
    simp
  rw [hd2]
  ring

/-- Higher-order singularity counterexample at $n = 2$: with kernel exponent $1 - \alpha - n$
and $n - 1 < \alpha < n$, taking $n = 2$, $\alpha = 3 / 2$, $\beta = 1 / 2$, and $f(t) = 1$
gives a non-integrable `biOrderRLOrder 2` integrand at $x = 1$ on $(0, 1)$. -/
theorem not_integrableOn_biOrderRLOrder_two_one :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 : ℝ) *
      (1 - t) ^ (1 - (3 / 2 : ℝ) - (2 : ℕ)) *
      Real.mittagLefflerOne (1 / 2) (-((1 / 2 : ℝ) / (1 - 1 / 2)) *
        (1 - t) ^ ((1 / 2 : ℝ) + 3 / 2))) (Ioo 0 1) := by
  intro hint
  apply not_integrableOn_two_sq_kernel
  exact IntegrableOn.congr_fun hint (fun t _ ↦ by ring) measurableSet_Ioo

/-- Right-sided kernel integrability: with the positive kernel argument
$(t - x)^{\beta + \alpha}$ and $\alpha < 1$, $\beta \in (0, 1)$, the exponentially damped
right-sided kernel $t \mapsto \mathrm{e}^{-t} k_{\alpha, \beta}(t - x)$ is Lebesgue integrable
on $(x, \infty)$ for every $x \in \mathbb{R}$. -/
theorem integrableOn_biOrderRight_exp {α β : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * biOrderKernelBase α β (t - x)) (Ioi x) := by
  have hg : IntegrableOn (fun y : ℝ ↦ Real.exp (-1 * y) * biOrderKernelBase α β y) (Ioi 0) :=
    integrableOn_exp_neg_mul_biOrderKernelBase_Ioi hα1 hβ0 hβ1 zero_lt_one
  have hind : Integrable
      (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun y : ℝ ↦ Real.exp (-1 * y) * biOrderKernelBase α β y) (t + -x)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hg).comp_add_right (-x)
  have heq : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun y : ℝ ↦ Real.exp (-1 * y) * biOrderKernelBase α β y) (t + -x)) =
      (Ioi x).indicator (fun t : ℝ ↦ Real.exp (-(t - x)) * biOrderKernelBase α β (t - x)) := by
    ext t
    by_cases ht : x < t
    · have ht0 : 0 < t + -x := by linarith
      rw [indicator_of_mem (mem_Ioi.mpr ht0), indicator_of_mem (mem_Ioi.mpr ht),
        ← sub_eq_add_neg, neg_one_mul]
    · have ht0 : ¬ 0 < t + -x := fun h ↦ ht (by linarith)
      rw [indicator_of_notMem ht0, indicator_of_notMem ht]
  rw [heq, integrable_indicator_iff measurableSet_Ioi] at hind
  refine IntegrableOn.congr_fun (hind.const_mul (Real.exp (-x))) (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma exp_sq_le_mittagLefflerOne_half {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t ^ 2) ≤ Real.mittagLefflerOne (1 / 2) t := by
  have hs := Real.hasSum_mittagLeffler (α := (1 / 2 : ℝ)) (by norm_num) 1 t
  have hle := tsum_comp_le_tsum_of_inj hs.summable
    (fun n ↦ div_nonneg (pow_nonneg ht n) (Real.Gamma_pos_of_pos (by positivity)).le)
    (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  rw [hs.tsum_eq, ← Real.mittagLefflerOne_def] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [pow_mul, show (1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) + 1 = (k : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

/-- Counterexample for the sign-flipped right-sided kernel at $x = 0$, $\alpha = \beta = 1 / 2$,
and $f(t) = \mathrm{e}^{-t}$: replacing $(t - x)^{\beta + \alpha}$ by
$(x - t)^{\beta + \alpha}$ turns the kernel argument positive ($t \ge 0$), causing
$\mathrm{e}^{-t} t^{-1/2} E_{1/2}(t) \ge 1$ on $(2, \infty)$ and breaking integrability on
$(0, \infty)$. -/
theorem not_integrableOn_literalRight_exp :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * (t - 0) ^ (-(1 / 2 : ℝ)) *
      Real.mittagLefflerOne (1 / 2)
        (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (0 - t) ^ ((1 / 2 : ℝ) + 1 / 2))) (Ioi 0) := by
  intro hint
  have hint2 := hint.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 2) := by
    refine hint2.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have harg : -((1 / 2 : ℝ) / (1 - 1 / 2)) * (0 - t) ^ ((1 / 2 : ℝ) + 1 / 2) = t := by
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
        show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, zero_sub, neg_one_mul, neg_neg]
    rw [norm_one, sub_zero, harg]
    have hml : Real.exp (t ^ 2) ≤ Real.mittagLefflerOne (1 / 2) t :=
      exp_sq_le_mittagLefflerOne_half ht0.le
    have hexp1 : t ≤ Real.exp (t ^ 2 - t) := by
      have hlin : t ≤ t ^ 2 - t := by nlinarith [ht2]
      exact (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t).trans
        (Real.exp_le_exp.mpr hlin)
    have hrpow1 : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hmul_pow : t ^ (-(1 / 2 : ℝ)) * t = t ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]
      congr 1
      norm_num
    calc (1 : ℝ) ≤ t ^ (1 / 2 : ℝ) := hrpow1
      _ = t ^ (-(1 / 2 : ℝ)) * t := hmul_pow.symm
      _ ≤ t ^ (-(1 / 2 : ℝ)) * Real.exp (t ^ 2 - t) :=
          mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg ht0.le _)
      _ = Real.exp (-t) * t ^ (-(1 / 2 : ℝ)) * Real.exp (t ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp (-t) * t ^ (-(1 / 2 : ℝ)) * Real.mittagLefflerOne (1 / 2) t :=
          mul_le_mul_of_nonneg_left hml
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · norm_num at h0
  · exact (by simp [Real.volume_Ioi] : ¬ volume (Ioi (2 : ℝ)) < ⊤) hfin

end Papers.arxiv_1604_05184
