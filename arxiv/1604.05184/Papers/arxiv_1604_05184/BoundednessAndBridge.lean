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

public import Papers.arxiv_1604_05184.Definitions
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Existence, Boundedness, Lipschitz Continuity, and AC–AR Bridge

Formalizes Section 3 of `arXiv:1604.05184` (`main.tex`), proving
continuity and uniform norm bounds on $C([0, T], \mathbb{R})$ for the left-sided Caputo-type
bi-order fractional derivative (`biOrderCaputo`), Lipschitz continuity in the
$C([0, T], \mathbb{R})$ norm, and the differential bridge identity relating `biOrderCaputo` ($AC$)
to `biOrderRL` ($AR$), along with explicit Lean counterexamples and repaired statements for the
three faulty formulas in Section 3.

## Main declarations

- `Papers.«arxiv-1604.05184».antitoneOn_biOrderKernelBase`,
  `Papers.«arxiv-1604.05184».biOrderCaputo_sub_abs_le_rpow`,
  `Papers.«arxiv-1604.05184».continuousOn_biOrderCaputo`: antitonicity of the kernel,
  $(1 - \alpha)$-Hölder continuity, and continuity on $[0, T]$.
- `Papers.«arxiv-1604.05184».abs_biOrderCaputo_le_antideriv`,
  `Papers.«arxiv-1604.05184».norm_biOrderCaputo_le_antideriv`,
  `Papers.«arxiv-1604.05184».abs_biOrderCaputo_le_gamma`,
  `Papers.«arxiv-1604.05184».norm_biOrderCaputo_le_gamma`: repaired pointwise and Banach-norm
  estimates for the existence bound.
- `Papers.«arxiv-1604.05184».not_integral_biOrderKernelBase_eq_paper_thm1`,
  `Papers.«arxiv-1604.05184».not_biOrderCaputo_le_paper_thm1`: counterexamples disproving the
  paper's integral identity and resulting existence constant.
- `Papers.«arxiv-1604.05184».abs_biOrderCaputo_sub_le_antideriv`,
  `Papers.«arxiv-1604.05184».norm_biOrderCaputo_sub_le_antideriv`,
  `Papers.«arxiv-1604.05184».abs_biOrderCaputo_sub_le_gamma`,
  `Papers.«arxiv-1604.05184».norm_biOrderCaputo_sub_le_gamma`,
  `Papers.«arxiv-1604.05184».not_biOrderCaputo_lipschitz_paper`: repaired Lipschitz estimates and
  counterexample to the paper's unintegrated kernel constant.
- `Papers.«arxiv-1604.05184».hasDerivAt_integral_biOrderKernelBase`,
  `Papers.«arxiv-1604.05184».biOrderCaputo_eq_biOrderRL_sub`: repaired $AC$–$AR$ bridge via
  Fubini's theorem and the one-dimensional fundamental theorem of calculus.
- `Papers.«arxiv-1604.05184».strictAntiOn_mittagLefflerOne_neg`,
  `Papers.«arxiv-1604.05184».not_biOrderCaputo_eq_paper_thm2`: strict antitonicity of
  $E_\beta(-\xi)$ on $[0, \infty)$ for $\beta \in (0, 1)$ and counterexample to the paper's
  boundary term omitting $\beta / (1 - \beta)$.

## Source correspondence

In `main.tex` (Section 3):
- Theorem 1 (Existence of $AC$, lines 277–327, eqs. (12)–(16)): `continuousOn_biOrderCaputo`,
  `abs_biOrderCaputo_le_antideriv`, `norm_biOrderCaputo_le_antideriv`,
  `abs_biOrderCaputo_le_gamma`, `norm_biOrderCaputo_le_gamma`; counterexamples
  `not_integral_biOrderKernelBase_eq_paper_thm1`, `not_biOrderCaputo_le_paper_thm1`.
- Test of Lipschitz continuity (lines 329–358, eqs. (17)–(18)):
  `abs_biOrderCaputo_sub_le_antideriv`, `norm_biOrderCaputo_sub_le_antideriv`,
  `abs_biOrderCaputo_sub_le_gamma`, `norm_biOrderCaputo_sub_le_gamma`; counterexample
  `not_biOrderCaputo_lipschitz_paper`.
- Theorem 2 ($AC$ vs $AR$ bridge, lines 360–412, eqs. (19)–(21)):
  `hasDerivAt_integral_biOrderKernelBase`, `biOrderCaputo_eq_biOrderRL_sub`; counterexample
  `not_biOrderCaputo_eq_paper_thm2`.

## Formalization notes

- Theorem 1 (eqs. (15)–(16), lines 315–327) incorrectly evaluates
  $\int_0^t y^{-\alpha} E_\beta(-\frac{\beta}{1-\beta} y^{\beta+\alpha})\,\mathrm{d}y$ as
  $t^{1-\alpha} E_{\beta,2}(-\frac{\beta}{1-\beta} t^{\beta+\alpha})$, missing the leading
  $(1-\alpha)^{-1}$ factor (`not_integral_biOrderKernelBase_eq_paper_thm1`,
  `not_biOrderCaputo_le_paper_thm1`).
- The Lipschitz estimate (eqs. (17)–(18), lines 348–357) drops the integral over $(0, t)$ and
  evaluates the kernel at $T$, giving $T^{-\alpha} E_\beta(-\frac{\beta}{1-\beta} T^{\beta+\alpha})$
  in place of the antiderivative $\Phi_{\alpha,\beta}(T)$ (`not_biOrderCaputo_lipschitz_paper`).
- Theorem 2 (eq. (21), lines 408–409) omits the factor $\beta / (1 - \beta)$ inside the
  Mittag-Leffler argument of the boundary term $G(t)$ (`not_biOrderCaputo_eq_paper_thm2`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_1604_05184

/-! ### Kernel Antitonicity, Hölder Regularity, and Continuity of `biOrderCaputo` -/

private lemma integral_Ioo_biOrderKernelBase_sub_eq {α β a x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hax : a ≤ x) :
    (∫ t in Ioo a x, biOrderKernelBase α β (x - t)) = biOrderKernelAntideriv α β (x - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
    intervalIntegral.integral_comp_sub_left (biOrderKernelBase α β) x, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hax), integral_Ioc_eq_integral_Ioo,
    integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 (sub_nonneg.mpr hax)]

/-- Antitonicity of `biOrderKernelBase α β` on $(0, \infty)$ for $\alpha \ge 0$ and
$\beta \in (0, 1)$. -/
theorem antitoneOn_biOrderKernelBase {α β : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    AntitoneOn (biOrderKernelBase α β) (Ioi 0) := by
  intro x hx y hy hxy
  rw [biOrderKernelBase_def, biOrderKernelBase_def]
  have hx0 : 0 < x := mem_Ioi.mp hx
  have h1 : y ^ (-α) ≤ x ^ (-α) := Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have h2 : Real.mittagLefflerOne β (-(β / (1 - β)) * y ^ (β + α)) ≤
      Real.mittagLefflerOne β (-(β / (1 - β)) * x ^ (β + α)) := by
    rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def, neg_mul, neg_mul]
    refine Real.antitoneOn_mittagLeffler_neg hβ0 hβ1.le hβ1.le
      (mem_Ici.mpr (mul_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le)
        (Real.rpow_nonneg hx0.le _)))
      (mem_Ici.mpr (mul_nonneg (div_nonneg hβ0.le (sub_pos.mpr hβ1).le)
        (Real.rpow_nonneg (hx0.trans_le hxy).le _))) ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxy (by positivity))
      (div_nonneg hβ0.le (sub_pos.mpr hβ1).le)
  exact mul_le_mul h1 h2 (mittagLefflerOne_kernel_mem_Ioc hβ0 hβ1 (hx0.trans_le hxy).le).1.le
    (Real.rpow_nonneg hx0.le _)

/-- Integrability of the `biOrderCaputo` integrand on $(a, x)$ for $\alpha < 1$, $\beta \in (0, 1)$,
and $x \in [a, X]$ when $f'$ is strongly measurable and bounded by $M$ on $(a, X)$. -/
theorem integrableOn_biOrderCaputo_of_bound {α β a X x M : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : x ∈ Icc a X) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioo a X)))
    (hM : ∀ t ∈ Ioo a X, |deriv f t| ≤ M) :
    IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x - t)) (Ioo a x) := by
  by_cases hax : a < x
  · have hsub : Ioo a x ⊆ Ioo a X := Ioo_subset_Ioo le_rfl hx.2
    have hk := integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := a) (x := x)
      hα1 hβ0 hβ1
    refine (hk.const_mul (max M 0)).mono' ?_ ?_
    · exact (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).mul
        (((continuousOn_biOrderKernelBase_Ioi hβ0).comp
          (continuousOn_const.sub continuousOn_id)
          fun t (ht : t ∈ Ioo a x) ↦ sub_pos.mpr ht.2).aestronglyMeasurable
          measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul,
        Real.norm_of_nonneg (biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr ht.2).le)]
      exact mul_le_mul_of_nonneg_right ((hM t (hsub ht)).trans (le_max_left M 0))
        (biOrderKernelBase_nonneg (α := α) hβ0 hβ1 (sub_pos.mpr ht.2).le)
  · push Not at hax
    rw [Ioo_eq_empty_of_le hax]
    exact integrableOn_empty

private lemma integral_Ioo_biOrderCaputo_sub_abs_le_rpow_of_le {α β a X M x₁ x₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx₁ : x₁ ∈ Icc a X) (hx₂ : x₂ ∈ Icc a X) (hx₁₂ : x₁ ≤ x₂) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioo a X)))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Ioo a X, |deriv f t| ≤ M) :
    |(∫ t in Ioo a x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) -
        (∫ t in Ioo a x₁, deriv f t * biOrderKernelBase α β (x₁ - t))| ≤
      M * (2 / (1 - α)) * (x₂ - x₁) ^ (1 - α) := by
  set δ : ℝ := x₂ - x₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hx₁₂
  have hint1 : IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₁ - t)) (Ioo a x₁) :=
    integrableOn_biOrderCaputo_of_bound hα1 hβ0 hβ1 hx₁ hf_meas hM
  have hint2 : IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₂ - t)) (Ioo a x₂) :=
    integrableOn_biOrderCaputo_of_bound hα1 hβ0 hβ1 hx₂ hf_meas hM
  have hint2_iv : IntervalIntegrable
      (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₂ - t)) volume a x₂ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₂.1).mpr hint2
  have hint2_a1 : IntervalIntegrable
      (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₂ - t)) volume a x₁ :=
    hint2_iv.mono_set (by rw [uIcc_of_le hx₁.1, uIcc_of_le hx₂.1]; exact Icc_subset_Icc le_rfl hx₁₂)
  have hint2_12 : IntervalIntegrable
      (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₂ - t)) volume x₁ x₂ :=
    hint2_iv.mono_set (by rw [uIcc_of_le hx₁₂, uIcc_of_le hx₂.1]; exact Icc_subset_Icc hx₁.1 le_rfl)
  have hint1_iv : IntervalIntegrable
      (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₁ - t)) volume a x₁ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁.1).mpr hint1
  have hsplit : (∫ t in Ioo a x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) -
        (∫ t in Ioo a x₁, deriv f t * biOrderKernelBase α β (x₁ - t)) =
      (∫ t in x₁..x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) +
        (∫ t in a..x₁, deriv f t *
          (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx₂.1, ← intervalIntegral.integral_of_le hx₁.1,
      ← intervalIntegral.integral_add_adjacent_intervals hint2_a1 hint2_12]
    have hsub : (∫ t in a..x₁, deriv f t * biOrderKernelBase α β (x₂ - t)) -
          (∫ t in a..x₁, deriv f t * biOrderKernelBase α β (x₁ - t)) =
        ∫ t in a..x₁, deriv f t *
          (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t)) := by
      rw [← intervalIntegral.integral_sub hint2_a1 hint1_iv]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    linarith
  have hterm1 : |∫ t in x₁..x₂, deriv f t * biOrderKernelBase α β (x₂ - t)| ≤
      M * (δ ^ (1 - α) / (1 - α)) := by
    rw [intervalIntegral.integral_of_le hx₁₂, integral_Ioc_eq_integral_Ioo]
    have hint12 : IntegrableOn (fun t : ℝ ↦ deriv f t * biOrderKernelBase α β (x₂ - t))
        (Ioo x₁ x₂) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁₂).mp hint2_12
    have hk12 : IntegrableOn (fun t : ℝ ↦ M * biOrderKernelBase α β (x₂ - t)) (Ioo x₁ x₂) :=
      ((integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := x₁) (x := x₂)
        hα1 hβ0 hβ1).const_mul M)
    have hle1 : |∫ t in Ioo x₁ x₂, deriv f t * biOrderKernelBase α β (x₂ - t)| ≤
        ∫ t in Ioo x₁ x₂, ‖deriv f t * biOrderKernelBase α β (x₂ - t)‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t ↦ deriv f t * biOrderKernelBase α β (x₂ - t))
          (μ := volume.restrict (Ioo x₁ x₂))
    have hle2 : (∫ t in Ioo x₁ x₂, ‖deriv f t * biOrderKernelBase α β (x₂ - t)‖) ≤
        ∫ t in Ioo x₁ x₂, M * biOrderKernelBase α β (x₂ - t) := by
      refine setIntegral_mono_on hint12.norm hk12 measurableSet_Ioo fun t ht ↦ ?_
      have htX : t ∈ Ioo a X := ⟨hx₁.1.trans_lt ht.1, ht.2.trans_le hx₂.2⟩
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr ht.2).le)]
      exact mul_le_mul_of_nonneg_right (hM t htX)
        (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr ht.2).le)
    have hle3 : (∫ t in Ioo x₁ x₂, M * biOrderKernelBase α β (x₂ - t)) ≤
        M * (δ ^ (1 - α) / (1 - α)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx₁₂,
        intervalIntegral.integral_comp_sub_left (biOrderKernelBase α β) x₂, sub_self,
        intervalIntegral.integral_of_le hδ, integral_Ioc_eq_integral_Ioo]
      exact mul_le_mul_of_nonneg_left (integral_Ioo_biOrderKernelBase_le hα1 hβ0 hβ1 hδ) hM0
    exact hle1.trans (hle2.trans hle3)
  have hterm2 : |∫ t in a..x₁, deriv f t *
        (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))| ≤
      M * (δ ^ (1 - α) / (1 - α)) := by
    rw [intervalIntegral.integral_of_le hx₁.1, integral_Ioc_eq_integral_Ioo]
    have hint_diff : IntegrableOn (fun t : ℝ ↦ deriv f t *
        (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))) (Ioo a x₁) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx₁.1).mp
        (hint2_a1.sub hint1_iv)).congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioo
    have hk_sub1 : IntegrableOn (fun t : ℝ ↦ biOrderKernelBase α β (x₁ - t)) (Ioo a x₁) :=
      integrableOn_biOrderKernelBase_sub_Ioo hα1 hβ0 hβ1
    have hk_sub2 : IntegrableOn (fun t : ℝ ↦ biOrderKernelBase α β (x₂ - t)) (Ioo a x₁) :=
      (integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := a) (x := x₂)
        hα1 hβ0 hβ1).mono_set (Ioo_subset_Ioo le_rfl hx₁₂)
    have hk_diff : IntegrableOn (fun t : ℝ ↦
        M * (biOrderKernelBase α β (x₁ - t) - biOrderKernelBase α β (x₂ - t))) (Ioo a x₁) :=
      (hk_sub1.sub hk_sub2).const_mul M
    have hle1 : |∫ t in Ioo a x₁, deriv f t *
          (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))| ≤
        ∫ t in Ioo a x₁, ‖deriv f t *
          (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun t ↦ deriv f t * (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t)))
        (μ := volume.restrict (Ioo a x₁))
    have hle2 : (∫ t in Ioo a x₁, ‖deriv f t *
          (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))‖) ≤
        ∫ t in Ioo a x₁, M * (biOrderKernelBase α β (x₁ - t) - biOrderKernelBase α β (x₂ - t)) := by
      refine setIntegral_mono_on hint_diff.norm hk_diff measurableSet_Ioo fun t ht ↦ ?_
      have htX : t ∈ Ioo a X := ⟨ht.1, ht.2.trans_le hx₁.2⟩
      have h1pos : 0 < x₁ - t := sub_pos.mpr ht.2
      have h12 : x₁ - t ≤ x₂ - t := sub_le_sub_right hx₁₂ t
      have hanti : biOrderKernelBase α β (x₂ - t) ≤ biOrderKernelBase α β (x₁ - t) :=
        antitoneOn_biOrderKernelBase hα0.le hβ0 hβ1 (mem_Ioi.mpr h1pos)
          (mem_Ioi.mpr (h1pos.trans_le h12)) h12
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
      exact mul_le_mul_of_nonneg_right (hM t htX) (sub_nonneg.mpr hanti)
    have hcov1 : (∫ t in Ioo a x₁, biOrderKernelBase α β (x₁ - t)) =
        ∫ u in Ioo 0 (x₁ - a), biOrderKernelBase α β u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx₁.1,
        intervalIntegral.integral_comp_sub_left (biOrderKernelBase α β) x₁, sub_self,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hx₁.1), integral_Ioc_eq_integral_Ioo]
    have hcov2 : (∫ t in Ioo a x₁, biOrderKernelBase α β (x₂ - t)) =
        ∫ v in Ioo δ (x₂ - a), biOrderKernelBase α β v := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx₁.1,
        intervalIntegral.integral_comp_sub_left (biOrderKernelBase α β) x₂,
        show x₂ - x₁ = δ from rfl,
        intervalIntegral.integral_of_le (sub_le_sub_left hx₁.1 x₂ : δ ≤ x₂ - a),
        integral_Ioc_eq_integral_Ioo]
    have hsub_set : Ioo 0 (x₁ - a) ⊆ Ioc 0 δ ∪ Ioo δ (x₂ - a) := by
      intro u hu
      rcases le_or_gt u δ with huδ | huδ
      · exact Or.inl ⟨hu.1, huδ⟩
      · exact Or.inr ⟨huδ, hu.2.trans_le (sub_le_sub_right hx₁₂ a)⟩
    have hint_big : IntegrableOn (biOrderKernelBase α β) (Ioc 0 (x₂ - a)) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1
    have hint_left : IntegrableOn (biOrderKernelBase α β) (Ioc 0 δ) :=
      hint_big.mono_set (Ioc_subset_Ioc le_rfl (by linarith [hx₁.1]))
    have hint_right : IntegrableOn (biOrderKernelBase α β) (Ioo δ (x₂ - a)) :=
      hint_big.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc hδ le_rfl))
    have hset_le : (∫ u in Ioo 0 (x₁ - a), biOrderKernelBase α β u) ≤
        (∫ u in Ioc 0 δ, biOrderKernelBase α β u) +
          (∫ v in Ioo δ (x₂ - a), biOrderKernelBase α β v) := by
      rw [← setIntegral_union (disjoint_left.mpr fun _ (hx1 : _ ∈ Ioc 0 δ)
          (hx2 : _ ∈ Ioo δ (x₂ - a)) ↦ hx1.2.not_gt hx2.1)
        measurableSet_Ioo hint_left hint_right]
      exact setIntegral_mono_set (hint_left.union hint_right)
        (ae_restrict_of_forall_mem (measurableSet_Ioc.union measurableSet_Ioo) fun u hu ↦ by
          rcases hu with hu1 | hu2
          · exact biOrderKernelBase_nonneg hβ0 hβ1 hu1.1.le
          · exact biOrderKernelBase_nonneg hβ0 hβ1 (hδ.trans hu2.1.le))
        (Eventually.of_forall fun _ hx ↦ hsub_set hx)
    have hle3 : (∫ t in Ioo a x₁,
          M * (biOrderKernelBase α β (x₁ - t) - biOrderKernelBase α β (x₂ - t))) ≤
        M * (δ ^ (1 - α) / (1 - α)) := by
      rw [integral_const_mul, integral_sub hk_sub1 hk_sub2, hcov1, hcov2]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      have h1 : (∫ u in Ioo 0 (x₁ - a), biOrderKernelBase α β u) -
          (∫ v in Ioo δ (x₂ - a), biOrderKernelBase α β v) ≤
          ∫ u in Ioc 0 δ, biOrderKernelBase α β u := by linarith
      rw [integral_Ioc_eq_integral_Ioo] at h1
      exact h1.trans (integral_Ioo_biOrderKernelBase_le hα1 hβ0 hβ1 hδ)
    exact hle1.trans (hle2.trans hle3)
  calc |(∫ t in Ioo a x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) -
          (∫ t in Ioo a x₁, deriv f t * biOrderKernelBase α β (x₁ - t))|
      = |(∫ t in x₁..x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) +
          (∫ t in a..x₁, deriv f t *
            (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t)))| := by
        rw [hsplit]
    _ ≤ |∫ t in x₁..x₂, deriv f t * biOrderKernelBase α β (x₂ - t)| +
          |∫ t in a..x₁, deriv f t *
            (biOrderKernelBase α β (x₂ - t) - biOrderKernelBase α β (x₁ - t))| := abs_add_le _ _
    _ ≤ M * (δ ^ (1 - α) / (1 - α)) + M * (δ ^ (1 - α) / (1 - α)) := add_le_add hterm1 hterm2
    _ = M * (2 / (1 - α)) * δ ^ (1 - α) := by ring

/-- $(1 - \alpha)$-Hölder continuity of `biOrderCaputo A α β a f` on $[a, X]$ for
$\alpha, \beta \in (0, 1)$ when $f'$ is strongly measurable and bounded by $M \ge 0$ on
$(a, X)$. -/
theorem biOrderCaputo_sub_abs_le_rpow {A : ℝ → ℝ} {α β a X M x₁ x₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx₁ : x₁ ∈ Icc a X) (hx₂ : x₂ ∈ Icc a X) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioo a X)))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Ioo a X, |deriv f t| ≤ M) :
    |biOrderCaputo A α β a f x₂ - biOrderCaputo A α β a f x₁| ≤
      |biOrderPrefactor A α β| * M * (2 / (1 - α)) * |x₂ - x₁| ^ (1 - α) := by
  rw [biOrderCaputo_def, biOrderCaputo_def, ← mul_sub, abs_mul]
  have hle : |(∫ t in Ioo a x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) -
      (∫ t in Ioo a x₁, deriv f t * biOrderKernelBase α β (x₁ - t))| ≤
      M * (2 / (1 - α)) * |x₂ - x₁| ^ (1 - α) := by
    rcases le_total x₁ x₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact integral_Ioo_biOrderCaputo_sub_abs_le_rpow_of_le hα0 hα1 hβ0 hβ1
        hx₁ hx₂ h12 hf_meas hM0 hM
    · rw [abs_sub_comm (∫ t in Ioo a x₂, deriv f t * biOrderKernelBase α β (x₂ - t)),
        abs_sub_comm x₂ x₁, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact integral_Ioo_biOrderCaputo_sub_abs_le_rpow_of_le hα0 hα1 hβ0 hβ1
        hx₂ hx₁ h21 hf_meas hM0 hM
  calc |biOrderPrefactor A α β| *
        |(∫ t in Ioo a x₂, deriv f t * biOrderKernelBase α β (x₂ - t)) -
          (∫ t in Ioo a x₁, deriv f t * biOrderKernelBase α β (x₁ - t))|
      ≤ |biOrderPrefactor A α β| * (M * (2 / (1 - α)) * |x₂ - x₁| ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |biOrderPrefactor A α β| * M * (2 / (1 - α)) * |x₂ - x₁| ^ (1 - α) := by ring

/-- Continuity of `biOrderCaputo A α β a f` on $[a, X]$ for $\alpha, \beta \in (0, 1)$ when $f'$
is strongly measurable and bounded by $M \ge 0$ on $(a, X)$. -/
theorem continuousOn_biOrderCaputo_of_bound (A : ℝ → ℝ) {α β a X M : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioo a X)))
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ Ioo a X, |deriv f t| ≤ M) :
    ContinuousOn (biOrderCaputo A α β a f) (Icc a X) := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have htend : Tendsto
      (fun y : ℝ ↦ |biOrderPrefactor A α β| * M * (2 / (1 - α)) * |y - x₀| ^ (1 - α))
      (𝓝[Icc a X] x₀) (𝓝 0) := by
    have hc : Continuous
        (fun y : ℝ ↦ |biOrderPrefactor A α β| * M * (2 / (1 - α)) * |y - x₀| ^ (1 - α)) :=
      continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (sub_pos.mpr hα1).le)
    simpa [Real.zero_rpow (sub_pos.mpr hα1).ne'] using
      (hc.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [norm_norm, Real.norm_eq_abs]
  exact biOrderCaputo_sub_abs_le_rpow hα0 hα1 hβ0 hβ1 hx₀ hy hf_meas hM0 hM

/-- Continuity of `biOrderCaputo A α β a f` on $[a, X]$ for $\alpha, \beta \in (0, 1)$ when
$f'$ is continuous on $[a, X]$. -/
theorem continuousOn_biOrderCaputo (A : ℝ → ℝ) {α β a X : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {f : ℝ → ℝ}
    (hf_deriv : ContinuousOn (deriv f) (Icc a X)) :
    ContinuousOn (biOrderCaputo A α β a f) (Icc a X) := by
  by_cases haX : a ≤ X
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_deriv
    exact continuousOn_biOrderCaputo_of_bound A hα0 hα1 hβ0 hβ1
      ((hf_deriv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (le_max_right M 0)
      fun t ht ↦ (hM t (Ioo_subset_Icc_self ht)).trans (le_max_left M 0)
  · rw [Icc_eq_empty haX]
    exact continuousOn_empty _

/-! ### Existence and Uniform Boundedness on $C([0, T], \mathbb{R})$ -/

private lemma biOrderPrefactor_nonneg {A : ℝ → ℝ} {α β : ℝ}
    (hα1 : α < 1) (hβ1 : β < 1) (hA : 0 ≤ A β) :
    0 ≤ biOrderPrefactor A α β := by
  rw [biOrderPrefactor_def]
  exact div_nonneg (div_nonneg hA (sub_pos.mpr hβ1).le)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le

private lemma biOrderKernelAntideriv_nonneg {α β y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 ≤ y) :
    0 ≤ biOrderKernelAntideriv α β y := by
  rw [← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hy]
  exact setIntegral_nonneg measurableSet_Ioo fun _ hu ↦ biOrderKernelBase_nonneg hβ0 hβ1 hu.1.le

/-- Pointwise sharp antiderivative bound for `biOrderCaputo` on $[0, T]$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta \ge 0$ under measurable
bounded derivative hypotheses. -/
theorem abs_biOrderCaputo_le_antideriv_of_bound {A : ℝ → ℝ} {α β T Θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ : 0 ≤ Θ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioo 0 T)))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv f t| ≤ Θ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |biOrderCaputo A α β 0 f t| ≤
      biOrderPrefactor A α β * Θ * biOrderKernelAntideriv α β T *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  set fC : C(Icc (0 : ℝ) T, ℝ) := ⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩
  have hpref : 0 ≤ biOrderPrefactor A α β := biOrderPrefactor_nonneg hα1 hβ1 hA
  have hint := integrableOn_biOrderCaputo_of_bound hα1 hβ0 hβ1 ht hf_meas hbound
  have hk := integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := 0) (x := t)
    hα1 hβ0 hβ1
  have hΘf : 0 ≤ Θ * ‖fC‖ := mul_nonneg hΘ (norm_nonneg _)
  have h1 : |∫ τ in Ioo 0 t, deriv f τ * biOrderKernelBase α β (t - τ)| ≤
      ∫ τ in Ioo 0 t, ‖deriv f τ * biOrderKernelBase α β (t - τ)‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun τ ↦ deriv f τ * biOrderKernelBase α β (t - τ))
        (μ := volume.restrict (Ioo 0 t))
  have h2 : (∫ τ in Ioo 0 t, ‖deriv f τ * biOrderKernelBase α β (t - τ)‖) ≤
      ∫ τ in Ioo 0 t, (Θ * ‖fC‖) * biOrderKernelBase α β (t - τ) := by
    refine setIntegral_mono_on hint.norm (hk.const_mul _) measurableSet_Ioo fun τ hτ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr hτ.2).le)]
    exact mul_le_mul_of_nonneg_right (hbound τ ⟨hτ.1, hτ.2.trans_le ht.2⟩)
      (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr hτ.2).le)
  have h3 : (∫ τ in Ioo 0 t, (Θ * ‖fC‖) * biOrderKernelBase α β (t - τ)) =
      (Θ * ‖fC‖) * biOrderKernelAntideriv α β t := by
    rw [integral_const_mul, integral_Ioo_biOrderKernelBase_sub_eq hα0 hα1 hβ0 hβ1 ht.1, sub_zero]
  have h4 : biOrderKernelAntideriv α β t ≤ biOrderKernelAntideriv α β T :=
    (strictMonoOn_biOrderKernelAntideriv hα0 hα1 hβ0 hβ1).monotoneOn
      (mem_Ici.mpr ht.1) (mem_Ici.mpr hT) ht.2
  rw [biOrderCaputo_def, abs_mul, abs_of_nonneg hpref]
  calc biOrderPrefactor A α β * |∫ τ in Ioo 0 t, deriv f τ * biOrderKernelBase α β (t - τ)|
      ≤ biOrderPrefactor A α β * ((Θ * ‖fC‖) * biOrderKernelAntideriv α β t) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) hpref
    _ ≤ biOrderPrefactor A α β * ((Θ * ‖fC‖) * biOrderKernelAntideriv α β T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hΘf) hpref
    _ = biOrderPrefactor A α β * Θ * biOrderKernelAntideriv α β T * ‖fC‖ := by ring

/-- Pointwise sharp antiderivative bound for `biOrderCaputo` on $[0, T]$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta \ge 0$ with continuous
derivative. -/
theorem abs_biOrderCaputo_le_antideriv {A : ℝ → ℝ} {α β T Θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ : 0 ≤ Θ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv f t| ≤ Θ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |biOrderCaputo A α β 0 f t| ≤
      biOrderPrefactor A α β * Θ * biOrderKernelAntideriv α β T *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ :=
  abs_biOrderCaputo_le_antideriv_of_bound hα0 hα1 hβ0 hβ1 hT hA hΘ hf_cont
    ((hf_deriv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) hbound ht

/-- Uniform Banach-norm bound on $C([0, T], \mathbb{R})$ in terms of `biOrderKernelAntideriv` for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta \ge 0$. -/
theorem norm_biOrderCaputo_le_antideriv {A : ℝ → ℝ} {α β T Θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ : 0 ≤ Θ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv f t| ≤ Θ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖) :
    ‖(⟨fun t : Icc (0 : ℝ) T ↦ biOrderCaputo A α β 0 f t.1,
      (continuousOn_biOrderCaputo A hα0 hα1 hβ0 hβ1 hf_deriv).domRestrict⟩ :
        C(Icc (0 : ℝ) T, ℝ))‖ ≤
      biOrderPrefactor A α β * Θ * biOrderKernelAntideriv α β T *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  have hC0 : 0 ≤ biOrderPrefactor A α β * Θ * biOrderKernelAntideriv α β T *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (biOrderPrefactor_nonneg hα1 hβ1 hA) hΘ)
      (biOrderKernelAntideriv_nonneg hα0 hα1 hβ0 hβ1 hT)) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ hC0]
  intro t
  exact abs_biOrderCaputo_le_antideriv hα0 hα1 hβ0 hβ1 hT hA hΘ hf_cont hf_deriv hbound t.2

private lemma prefactor_mul_antideriv_le_gamma {A : ℝ → ℝ} {α β T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) (hA : 0 ≤ A β) :
    biOrderPrefactor A α β * biOrderKernelAntideriv α β T ≤
      (A β / ((1 - β) * Real.Gamma (2 - α))) * T ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : (1 - α) * Real.Gamma (1 - α) = Real.Gamma (2 - α) := by
    rw [show (2 - α : ℝ) = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  have hanti : biOrderKernelAntideriv α β T ≤ T ^ (1 - α) / (1 - α) := by
    rw [← integral_Ioo_biOrderKernelBase_eq_antideriv hα0 hα1 hβ0 hβ1 hT]
    exact integral_Ioo_biOrderKernelBase_le hα1 hβ0 hβ1 hT
  calc biOrderPrefactor A α β * biOrderKernelAntideriv α β T
      ≤ biOrderPrefactor A α β * (T ^ (1 - α) / (1 - α)) :=
        mul_le_mul_of_nonneg_left hanti (biOrderPrefactor_nonneg hα1 hβ1 hA)
    _ = (A β / ((1 - β) * ((1 - α) * Real.Gamma (1 - α)))) * T ^ (1 - α) := by
        rw [biOrderPrefactor_def]
        field_simp [(sub_pos.mpr hβ1).ne', h1α.ne', (Real.Gamma_pos_of_pos h1α).ne']
    _ = (A β / ((1 - β) * Real.Gamma (2 - α))) * T ^ (1 - α) := by rw [hG]

/-- Pointwise closed-form Gamma bound for `biOrderCaputo` on $[0, T]$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta \ge 0$ under measurable
bounded derivative hypotheses. -/
theorem abs_biOrderCaputo_le_gamma_of_bound {A : ℝ → ℝ} {α β T Θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ : 0 ≤ Θ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_meas : AEStronglyMeasurable (deriv f) (volume.restrict (Ioo 0 T)))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv f t| ≤ Θ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |biOrderCaputo A α β 0 f t| ≤
      (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ * T ^ (1 - α) *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  set fC : C(Icc (0 : ℝ) T, ℝ) := ⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩
  have h1 := abs_biOrderCaputo_le_antideriv_of_bound hα0 hα1 hβ0 hβ1 hT hA hΘ hf_cont
    hf_meas hbound ht
  have h2 := prefactor_mul_antideriv_le_gamma hα0 hα1 hβ0 hβ1 hT hA
  have hΘf : 0 ≤ Θ * ‖fC‖ := mul_nonneg hΘ (norm_nonneg _)
  calc |biOrderCaputo A α β 0 f t|
      ≤ (biOrderPrefactor A α β * biOrderKernelAntideriv α β T) * (Θ * ‖fC‖) := by
        linarith
    _ ≤ ((A β / ((1 - β) * Real.Gamma (2 - α))) * T ^ (1 - α)) * (Θ * ‖fC‖) :=
        mul_le_mul_of_nonneg_right h2 hΘf
    _ = (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ * T ^ (1 - α) * ‖fC‖ := by ring

/-- Pointwise closed-form Gamma bound for `biOrderCaputo` on $[0, T]$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta \ge 0$ with continuous
derivative. -/
theorem abs_biOrderCaputo_le_gamma {A : ℝ → ℝ} {α β T Θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ : 0 ≤ Θ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv f t| ≤ Θ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |biOrderCaputo A α β 0 f t| ≤
      (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ * T ^ (1 - α) *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ :=
  abs_biOrderCaputo_le_gamma_of_bound hα0 hα1 hβ0 hβ1 hT hA hΘ hf_cont
    ((hf_deriv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) hbound ht

/-- Uniform closed-form Gamma Banach-norm bound on $C([0, T], \mathbb{R})$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta \ge 0$ with continuous
derivative. -/
theorem norm_biOrderCaputo_le_gamma {A : ℝ → ℝ} {α β T Θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ : 0 ≤ Θ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv f t| ≤ Θ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖) :
    ‖(⟨fun t : Icc (0 : ℝ) T ↦ biOrderCaputo A α β 0 f t.1,
      (continuousOn_biOrderCaputo A hα0 hα1 hβ0 hβ1 hf_deriv).domRestrict⟩ :
        C(Icc (0 : ℝ) T, ℝ))‖ ≤
      (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ * T ^ (1 - α) *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hC0 : 0 ≤ (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ * T ^ (1 - α) *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hA (mul_nonneg (sub_pos.mpr hβ1).le hG.le))
      hΘ) (Real.rpow_nonneg hT _)) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ hC0]
  intro t
  exact abs_biOrderCaputo_le_gamma hα0 hα1 hβ0 hβ1 hT hA hΘ hf_cont hf_deriv hbound t.2

/-! ### Counterexamples to the Paper's Existence Bound -/

/-- Lower bound $\frac{1}{2} \le \Gamma(x)$ for all $x \ge 1$. -/
theorem one_half_le_Gamma_of_one_le {x : ℝ} (hx : 1 ≤ x) : (1 / 2 : ℝ) ≤ Real.Gamma x := by
  rcases le_or_gt 2 x with h2 | h2
  · have h1 : (1 : ℝ) ≤ Real.Gamma x := by
      simpa only [Real.Gamma_two] using
        Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2) h2
    linarith
  · have hx0 : 0 < x := by linarith
    have hx1 : 2 ≤ x + 1 := by linarith
    have h1 : (1 : ℝ) ≤ Real.Gamma (x + 1) := by
      simpa only [Real.Gamma_two] using
        Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx1) hx1
    rw [Real.Gamma_add_one hx0.ne'] at h1
    have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    have hle : x * Real.Gamma x ≤ 2 * Real.Gamma x := mul_le_mul_of_nonneg_right h2.le hGpos.le
    linarith

/-- Explicit lower bound $13 / 15 \le E_{1/2}(-1 / 16)$ obtained by bounding the tail series
against a geometric series. -/
theorem thirteen_div_fifteen_le_mittagLefflerOne_half :
    (13 / 15 : ℝ) ≤ Real.mittagLefflerOne (1 / 2) (-1 / 16) := by
  rw [Real.mittagLefflerOne_def]
  have hs := (Real.hasSum_mittagLeffler (α := (1 / 2 : ℝ)) (by norm_num) 1 (-1 / 16)).summable
  rw [← (Real.hasSum_mittagLeffler (α := (1 / 2 : ℝ)) (by norm_num) 1 (-1 / 16)).tsum_eq,
    hs.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, div_one]
  have hs_tail : Summable fun k : ℕ ↦
      (-1 / 16 : ℝ) ^ (k + 1) / Real.Gamma ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) :=
    hs.comp_injective (add_left_injective 1)
  have hgeom : HasSum (fun k : ℕ ↦ -(2 * (1 / 16 : ℝ) ^ (k + 1))) (-(2 / 15 : ℝ)) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (-(2 * (1 / 16 : ℝ)))
    have hval : -(2 * (1 / 16 : ℝ)) * (1 - 1 / 16 : ℝ)⁻¹ = -(2 / 15 : ℝ) := by norm_num
    rw [hval] at hg
    refine hg.congr_fun fun k ↦ ?_
    rw [pow_succ']
    ring
  have hle : -(2 / 15 : ℝ) ≤
      ∑' k : ℕ, (-1 / 16 : ℝ) ^ (k + 1) / Real.Gamma ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) := by
    rw [← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hgeom.summable hs_tail
    have harg : (1 : ℝ) ≤ (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hG := one_half_le_Gamma_of_one_le harg
    have hGpos : 0 < Real.Gamma ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) := by linarith
    have habs : |(-1 / 16 : ℝ) ^ (k + 1) / Real.Gamma ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1)| ≤
        2 * (1 / 16 : ℝ) ^ (k + 1) := by
      rw [abs_div, abs_pow, abs_of_pos hGpos, show |(-1 / 16 : ℝ)| = 1 / 16 by norm_num]
      rw [div_le_iff₀ hGpos]
      calc (1 / 16 : ℝ) ^ (k + 1) = 2 * (1 / 16 : ℝ) ^ (k + 1) * (1 / 2) := by ring
        _ ≤ 2 * (1 / 16 : ℝ) ^ (k + 1) *
            Real.Gamma ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
    linarith [(abs_le.mp habs).1]
  linarith

/-- Explicit lower bound $13 / 30 \le \int_{(0, 1/16)} k_{1/2, 1/2}(u)\,\mathrm{d}u$. -/
theorem thirteen_div_thirty_le_integral_biOrderKernelBase :
    (13 / 30 : ℝ) ≤ ∫ u in Ioo 0 (1 / 16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u := by
  have hint_r : IntegrableOn (fun u : ℝ ↦ (13 / 15 : ℝ) * u ^ (-(1 / 2 : ℝ))) (Ioo 0 (1 / 16)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16)).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 16)
        (r := -(1 / 2 : ℝ)) (by norm_num))).const_mul _
  have hint_k : IntegrableOn (biOrderKernelBase (1 / 2) (1 / 2)) (Ioo 0 (1 / 16)) :=
    integrableOn_biOrderKernelBase_Ioo (by norm_num) (by norm_num) (by norm_num)
  have hmono : (∫ u in Ioo 0 (1 / 16 : ℝ), (13 / 15 : ℝ) * u ^ (-(1 / 2 : ℝ))) ≤
      ∫ u in Ioo 0 (1 / 16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u := by
    refine setIntegral_mono_on hint_r hint_k measurableSet_Ioo fun u hu ↦ ?_
    rw [biOrderKernelBase_def, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, neg_one_mul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hanti : Real.mittagLefflerOne (1 / 2) (-1 / 16) ≤ Real.mittagLefflerOne (1 / 2) (-u) := by
      rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def, show (-1 / 16 : ℝ) = -(1 / 16) by
        norm_num]
      exact Real.antitoneOn_mittagLeffler_neg (by norm_num) (by norm_num) (by norm_num)
        (mem_Ici.mpr hu.1.le) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 16)) hu.2.le
    calc (13 / 15 : ℝ) * u ^ (-(1 / 2 : ℝ))
        = u ^ (-(1 / 2 : ℝ)) * (13 / 15 : ℝ) := mul_comm _ _
      _ ≤ u ^ (-(1 / 2 : ℝ)) * Real.mittagLefflerOne (1 / 2) (-u) :=
        mul_le_mul_of_nonneg_left (thirteen_div_fifteen_le_mittagLefflerOne_half.trans hanti)
          (Real.rpow_nonneg hu.1.le _)
  have heval : (∫ u in Ioo 0 (1 / 16 : ℝ), (13 / 15 : ℝ) * u ^ (-(1 / 2 : ℝ))) = 13 / 30 := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 16),
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
    have hpow : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    norm_num
  linarith

/-- Counterexample disproving the candidate antiderivative formula
$t^{1-\alpha} E_{\beta,2}\bigl(-\frac{\beta}{1-\beta} t^{\beta+\alpha}\bigr)$ at
$\alpha = \beta = 1/2$ and $t = 1/16$. -/
theorem not_integral_biOrderKernelBase_eq_paper_thm1 :
    (1 / 16 : ℝ) ^ (1 - (1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) 2
        (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 / 16 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2)) <
      ∫ u in Ioo 0 (1 / 16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u := by
  have hpow1 : (1 / 16 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 / 4 := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have harg : -((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 / 16 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) = -(1 / 16) := by
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hml : Real.mittagLeffler (1 / 2) 2 (-(1 / 16 : ℝ)) ≤ 1 := by
    simpa only [Real.Gamma_two, inv_one] using
      Real.mittagLeffler_neg_le_inv_Gamma (α := 1 / 2) (β := 2) (ξ := 1 / 16)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hpow1, harg]
  have hupper : (1 / 4 : ℝ) * Real.mittagLeffler (1 / 2) 2 (-(1 / 16 : ℝ)) ≤ 1 / 4 := by linarith
  exact hupper.trans_lt (by linarith [thirteen_div_thirty_le_integral_biOrderKernelBase])

private lemma norm_id_Icc_eq {T : ℝ} (hT : 0 ≤ T) :
    ‖(⟨fun t : Icc (0 : ℝ) T ↦ id t.1, continuousOn_id.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ =
      T := by
  set fC : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t : Icc (0 : ℝ) T ↦ id t.1, continuousOn_id.domRestrict⟩
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ hT]
    intro t
    change |t.1| ≤ T
    rw [abs_of_nonneg t.2.1]
    exact t.2.2
  · have hcoe := fC.norm_coe_le_norm ⟨T, right_mem_Icc.mpr hT⟩
    simpa only [fC, ContinuousMap.coe_mk, id_eq, Real.norm_eq_abs, abs_of_nonneg hT] using hcoe

/-- Counterexample disproving the $E_{\beta, 2}$ upper bound at $A \equiv 1$,
$\alpha = \beta = 1/2$, $T = 1/16$, $\Theta = 16$, and $f = \mathrm{id}$. -/
theorem not_biOrderCaputo_le_paper_thm1 :
    let A : ℝ → ℝ := fun _ ↦ 1
    let T : ℝ := 1 / 16
    let Θ : ℝ := 16
    let fC : C(Icc (0 : ℝ) T, ℝ) :=
      ⟨fun t : Icc (0 : ℝ) T ↦ id t.1, continuousOn_id.domRestrict⟩
    (∀ t ∈ Ioo 0 T, |deriv id t| ≤ Θ * ‖fC‖) ∧
      ‖fC‖ * (biOrderPrefactor A (1 / 2) (1 / 2) * Θ * T ^ (1 - (1 / 2 : ℝ)) *
        Real.mittagLeffler (1 / 2) 2
          (-((1 / 2 : ℝ) / (1 - 1 / 2)) * T ^ ((1 / 2 : ℝ) + 1 / 2))) <
        |biOrderCaputo A (1 / 2) (1 / 2) 0 id T| := by
  intro A T Θ fC
  have hnorm : ‖fC‖ = 1 / 16 := norm_id_Icc_eq (by norm_num : (0 : ℝ) ≤ 1 / 16)
  constructor
  · intro t _
    simp [Θ, hnorm]
  · have hpref_pos : 0 < biOrderPrefactor A (1 / 2) (1 / 2) := by
      rw [biOrderPrefactor_def]
      exact div_pos (div_pos one_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
    have hcap : biOrderCaputo A (1 / 2) (1 / 2) 0 id T =
        biOrderPrefactor A (1 / 2) (1 / 2) *
          ∫ u in Ioo 0 (1 / 16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u := by
      rw [biOrderCaputo_id_eq A (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) ≤ 1 / 16), sub_zero,
        ← integral_Ioo_biOrderKernelBase_eq_antideriv (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]
    have hrhs_nonneg : 0 ≤ biOrderCaputo A (1 / 2) (1 / 2) 0 id T := by
      rw [hcap]
      exact mul_nonneg hpref_pos.le
        (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
          biOrderKernelBase_nonneg (by norm_num) (by norm_num) hu.1.le)
    rw [abs_of_nonneg hrhs_nonneg, hcap, hnorm]
    calc (1 / 16 : ℝ) * (biOrderPrefactor A (1 / 2) (1 / 2) * 16 * T ^ (1 - (1 / 2 : ℝ)) *
          Real.mittagLeffler (1 / 2) 2
            (-((1 / 2 : ℝ) / (1 - 1 / 2)) * T ^ ((1 / 2 : ℝ) + 1 / 2)))
        = biOrderPrefactor A (1 / 2) (1 / 2) *
            ((1 / 16 : ℝ) ^ (1 - (1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) 2
              (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 / 16 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2))) := by
          dsimp only [T]; ring
      _ < biOrderPrefactor A (1 / 2) (1 / 2) *
            ∫ u in Ioo 0 (1 / 16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u :=
          mul_lt_mul_of_pos_left not_integral_biOrderKernelBase_eq_paper_thm1 hpref_pos

/-! ### Lipschitz Continuity on $C([0, T], \mathbb{R})$ and Counterexample -/

private lemma aesm_deriv_sub_Ioo {T : ℝ} {f g : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hg_deriv : ContinuousOn (deriv g) (Icc 0 T)) :
    AEStronglyMeasurable (deriv (f - g)) (volume.restrict (Ioo 0 T)) := by
  have hcont : ContinuousOn (deriv (f - g)) (Ioo 0 T) := by
    refine ((hf_deriv.sub hg_deriv).mono Ioo_subset_Icc_self).congr fun t ht ↦ ?_
    exact deriv_sub (hf_diff t ht) (hg_diff t ht)
  exact hcont.aestronglyMeasurable measurableSet_Ioo

/-- Pointwise sharp antiderivative Lipschitz estimate for `biOrderCaputo` on $[0, T]$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta_1 \ge 0$ for functions
differentiable on $(0, T)$ with continuous derivatives on $[0, T]$. -/
theorem abs_biOrderCaputo_sub_le_antideriv {A : ℝ → ℝ} {α β T Θ₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ₁ : 0 ≤ Θ₁) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hf_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hg_deriv : ContinuousOn (deriv g) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv (f - g) t| ≤ Θ₁ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |biOrderCaputo A α β 0 f t - biOrderCaputo A α β 0 g t| ≤
      biOrderPrefactor A α β * Θ₁ * biOrderKernelAntideriv α β T *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
          (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  have hsub_eq : biOrderCaputo A α β 0 f t - biOrderCaputo A α β 0 g t =
      biOrderCaputo A α β 0 (f - g) t :=
    (biOrderCaputo_sub hα1 hβ0 hβ1
      (fun s hs ↦ hf_diff s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs ↦ hg_diff s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (hf_deriv.mono (Icc_subset_Icc le_rfl ht.2))
      (hg_deriv.mono (Icc_subset_Icc le_rfl ht.2))).symm
  have hfgC : (⟨fun s : Icc (0 : ℝ) T ↦ (f - g) s.1, (hf_cont.sub hg_cont).domRestrict⟩ :
        C(Icc (0 : ℝ) T, ℝ)) =
      (⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) := by
    ext s; rfl
  rw [hsub_eq, ← hfgC]
  exact abs_biOrderCaputo_le_antideriv_of_bound hα0 hα1 hβ0 hβ1 hT hA hΘ₁ (hf_cont.sub hg_cont)
    (aesm_deriv_sub_Ioo hf_diff hg_diff hf_deriv hg_deriv)
    (fun s hs ↦ by simpa only [hfgC] using hbound s hs) ht

/-- Banach-norm sharp antiderivative Lipschitz estimate on $C([0, T], \mathbb{R})$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta_1 \ge 0$ for functions
differentiable on $(0, T)$ with continuous derivatives on $[0, T]$. -/
theorem norm_biOrderCaputo_sub_le_antideriv {A : ℝ → ℝ} {α β T Θ₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ₁ : 0 ≤ Θ₁) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hf_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hg_deriv : ContinuousOn (deriv g) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv (f - g) t| ≤ Θ₁ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖) :
    ‖(⟨fun t : Icc (0 : ℝ) T ↦ biOrderCaputo A α β 0 f t.1,
        (continuousOn_biOrderCaputo A hα0 hα1 hβ0 hβ1 hf_deriv).domRestrict⟩ :
          C(Icc (0 : ℝ) T, ℝ)) -
      (⟨fun t : Icc (0 : ℝ) T ↦ biOrderCaputo A α β 0 g t.1,
        (continuousOn_biOrderCaputo A hα0 hα1 hβ0 hβ1 hg_deriv).domRestrict⟩ :
          C(Icc (0 : ℝ) T, ℝ))‖ ≤
      biOrderPrefactor A α β * Θ₁ * biOrderKernelAntideriv α β T *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
          (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  have hC0 : 0 ≤ biOrderPrefactor A α β * Θ₁ * biOrderKernelAntideriv α β T *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (biOrderPrefactor_nonneg hα1 hβ1 hA) hΘ₁)
      (biOrderKernelAntideriv_nonneg hα0 hα1 hβ0 hβ1 hT)) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ hC0]
  intro t
  exact abs_biOrderCaputo_sub_le_antideriv hα0 hα1 hβ0 hβ1 hT hA hΘ₁ hf_cont hg_cont
    hf_diff hg_diff hf_deriv hg_deriv hbound t.2

/-- Pointwise closed-form Gamma Lipschitz estimate for `biOrderCaputo` on $[0, T]$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta_1 \ge 0$ for functions
differentiable on $(0, T)$ with continuous derivatives on $[0, T]$. -/
theorem abs_biOrderCaputo_sub_le_gamma {A : ℝ → ℝ} {α β T Θ₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ₁ : 0 ≤ Θ₁) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hf_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hg_deriv : ContinuousOn (deriv g) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv (f - g) t| ≤ Θ₁ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |biOrderCaputo A α β 0 f t - biOrderCaputo A α β 0 g t| ≤
      (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ₁ * T ^ (1 - α) *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
          (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  have h1 := abs_biOrderCaputo_sub_le_antideriv hα0 hα1 hβ0 hβ1 hT hA hΘ₁ hf_cont hg_cont
    hf_diff hg_diff hf_deriv hg_deriv hbound ht
  have h2 := prefactor_mul_antideriv_le_gamma hα0 hα1 hβ0 hβ1 hT hA
  set diffNorm := ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
    (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖
  have hΘf : 0 ≤ Θ₁ * diffNorm := mul_nonneg hΘ₁ (norm_nonneg _)
  calc |biOrderCaputo A α β 0 f t - biOrderCaputo A α β 0 g t|
      ≤ (biOrderPrefactor A α β * biOrderKernelAntideriv α β T) * (Θ₁ * diffNorm) := by
        linarith
    _ ≤ ((A β / ((1 - β) * Real.Gamma (2 - α))) * T ^ (1 - α)) * (Θ₁ * diffNorm) :=
        mul_le_mul_of_nonneg_right h2 hΘf
    _ = (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ₁ * T ^ (1 - α) * diffNorm := by ring

/-- Banach-norm closed-form Gamma Lipschitz estimate on $C([0, T], \mathbb{R})$ for
$\alpha, \beta \in (0, 1)$, $T \ge 0$, $A(\beta) \ge 0$, and $\Theta_1 \ge 0$ for functions
differentiable on $(0, T)$ with continuous derivatives on $[0, T]$. -/
theorem norm_biOrderCaputo_sub_le_gamma {A : ℝ → ℝ} {α β T Θ₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T)
    (hA : 0 ≤ A β) (hΘ₁ : 0 ≤ Θ₁) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hf_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t)
    (hg_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ g t)
    (hf_deriv : ContinuousOn (deriv f) (Icc 0 T))
    (hg_deriv : ContinuousOn (deriv g) (Icc 0 T))
    (hbound : ∀ t ∈ Ioo 0 T, |deriv (f - g) t| ≤ Θ₁ *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖) :
    ‖(⟨fun t : Icc (0 : ℝ) T ↦ biOrderCaputo A α β 0 f t.1,
        (continuousOn_biOrderCaputo A hα0 hα1 hβ0 hβ1 hf_deriv).domRestrict⟩ :
          C(Icc (0 : ℝ) T, ℝ)) -
      (⟨fun t : Icc (0 : ℝ) T ↦ biOrderCaputo A α β 0 g t.1,
        (continuousOn_biOrderCaputo A hα0 hα1 hβ0 hβ1 hg_deriv).domRestrict⟩ :
          C(Icc (0 : ℝ) T, ℝ))‖ ≤
      (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ₁ * T ^ (1 - α) *
        ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
          (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ := by
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hC0 : 0 ≤ (A β / ((1 - β) * Real.Gamma (2 - α))) * Θ₁ * T ^ (1 - α) *
      ‖(⟨fun s : Icc (0 : ℝ) T ↦ f s.1, hf_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) -
        (⟨fun s : Icc (0 : ℝ) T ↦ g s.1, hg_cont.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ))‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hA (mul_nonneg (sub_pos.mpr hβ1).le hG.le))
      hΘ₁) (Real.rpow_nonneg hT _)) (norm_nonneg _)
  rw [ContinuousMap.norm_le _ hC0]
  intro t
  exact abs_biOrderCaputo_sub_le_gamma hα0 hα1 hβ0 hβ1 hT hA hΘ₁ hf_cont hg_cont
    hf_diff hg_diff hf_deriv hg_deriv hbound t.2

/-- Counterexample disproving the unintegrated-kernel Lipschitz constant at $A \equiv 1$,
$\alpha = \beta = 1/2$, $T = 16$, $\Theta_1 = 1/16$, $f = \mathrm{id}$, and $g = 0$. -/
theorem not_biOrderCaputo_lipschitz_paper :
    let A : ℝ → ℝ := fun _ ↦ 1
    let T : ℝ := 16
    let Θ₁ : ℝ := 1 / 16
    let fC : C(Icc (0 : ℝ) T, ℝ) :=
      ⟨fun t : Icc (0 : ℝ) T ↦ id t.1, continuousOn_id.domRestrict⟩
    let gC : C(Icc (0 : ℝ) T, ℝ) :=
      ⟨fun t : Icc (0 : ℝ) T ↦ (0 : ℝ → ℝ) t.1, continuousOn_const.domRestrict⟩
    let L : ℝ := biOrderPrefactor A (1 / 2) (1 / 2) * Θ₁ * T ^ (-(1 / 2 : ℝ)) *
      Real.mittagLefflerOne (1 / 2)
        (-((1 / 2 : ℝ) / (1 - 1 / 2)) * T ^ ((1 / 2 : ℝ) + 1 / 2))
    (∀ t ∈ Ioo 0 T, |deriv (id - (0 : ℝ → ℝ)) t| ≤ Θ₁ * ‖fC - gC‖) ∧
      L * ‖fC - gC‖ < |biOrderCaputo A (1 / 2) (1 / 2) 0 id T -
        biOrderCaputo A (1 / 2) (1 / 2) 0 0 T| := by
  intro A T Θ₁ fC gC L
  have hgC0 : gC = 0 := by ext t; rfl
  have hnorm : ‖fC - gC‖ = 16 := by
    rw [hgC0, sub_zero]
    exact norm_id_Icc_eq (by norm_num : (0 : ℝ) ≤ 16)
  constructor
  · intro t _
    have hid : id - (0 : ℝ → ℝ) = id := by ext s; simp
    rw [hid, hnorm]
    simp [Θ₁]
  · have hpref_pos : 0 < biOrderPrefactor A (1 / 2) (1 / 2) := by
      rw [biOrderPrefactor_def]
      exact div_pos (div_pos one_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
    have hpow : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hml : Real.mittagLefflerOne (1 / 2)
        (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (16 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2)) ≤ 1 :=
      (mittagLefflerOne_kernel_mem_Ioc (α := 1 / 2) (β := 1 / 2) (y := 16)
        (by norm_num) (by norm_num) (by norm_num)).2
    have hL_le : L * ‖fC - gC‖ ≤ biOrderPrefactor A (1 / 2) (1 / 2) * (1 / 4 : ℝ) := by
      dsimp only [L, T, Θ₁]
      rw [hnorm, hpow]
      have heq : biOrderPrefactor A (1 / 2) (1 / 2) * (1 / 16 : ℝ) * (1 / 4 : ℝ) *
          Real.mittagLefflerOne (1 / 2)
            (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (16 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2)) * 16 =
          biOrderPrefactor A (1 / 2) (1 / 2) * (1 / 4 : ℝ) *
            Real.mittagLefflerOne (1 / 2)
              (-((1 / 2 : ℝ) / (1 - 1 / 2)) * (16 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2)) := by ring
      rw [heq]
      exact mul_le_of_le_one_right (mul_nonneg hpref_pos.le (by norm_num)) hml
    have hint_mono : (13 / 30 : ℝ) ≤ ∫ u in Ioo 0 (16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u :=
      thirteen_div_thirty_le_integral_biOrderKernelBase.trans
        (setIntegral_mono_set
          (integrableOn_biOrderKernelBase_Ioo (by norm_num) (by norm_num) (by norm_num))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
            biOrderKernelBase_nonneg (by norm_num) (by norm_num) hu.1.le)
          (Eventually.of_forall fun _ hx ↦
            Ioo_subset_Ioo le_rfl (by norm_num : (1 / 16 : ℝ) ≤ 16) hx))
    have hcap : biOrderCaputo A (1 / 2) (1 / 2) 0 id T -
        biOrderCaputo A (1 / 2) (1 / 2) 0 0 T =
        biOrderPrefactor A (1 / 2) (1 / 2) *
          ∫ u in Ioo 0 (16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u := by
      rw [biOrderCaputo_zero, sub_zero, biOrderCaputo_id_eq A (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 16), sub_zero,
        ← integral_Ioo_biOrderKernelBase_eq_antideriv (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)]
    have hrhs_nn : 0 ≤ biOrderCaputo A (1 / 2) (1 / 2) 0 id T -
        biOrderCaputo A (1 / 2) (1 / 2) 0 0 T := by
      rw [hcap]
      exact mul_nonneg hpref_pos.le
        (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
          biOrderKernelBase_nonneg (by norm_num) (by norm_num) hu.1.le)
    rw [abs_of_nonneg hrhs_nn, hcap]
    calc L * ‖fC - gC‖ ≤ biOrderPrefactor A (1 / 2) (1 / 2) * (1 / 4 : ℝ) := hL_le
      _ < biOrderPrefactor A (1 / 2) (1 / 2) * (13 / 30 : ℝ) :=
          mul_lt_mul_of_pos_left (by norm_num) hpref_pos
      _ ≤ biOrderPrefactor A (1 / 2) (1 / 2) *
            ∫ u in Ioo 0 (16 : ℝ), biOrderKernelBase (1 / 2) (1 / 2) u :=
          mul_le_mul_of_nonneg_left hint_mono hpref_pos.le

/-! ### Repaired AC–AR Differential Bridge -/

private lemma integral_Ioo_f_mul_biOrderKernelBase_eq {α β a X y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : y ∈ Icc a X)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a X))
    (hf_diff : ∀ t ∈ Ioo a X, DifferentiableAt ℝ f t)
    (hf_deriv : ContinuousOn (deriv f) (Icc a X)) :
    (∫ t in Ioo a y, f t * biOrderKernelBase α β (y - t)) =
      (∫ s in a..y, ∫ t in Ioo a s, deriv f t * biOrderKernelBase α β (s - t)) +
        f a * ∫ s in a..y, biOrderKernelBase α β (s - a) := by
  rcases hy.1.eq_or_lt with rfl | hay
  · simp
  let k := biOrderKernelBase α β
  let F : ℝ → ℝ → ℝ := fun s t ↦ if t < s then deriv f t * k (s - t) else 0
  let μ : Measure ℝ := volume.restrict (Ioo a y)
  let U : Set (ℝ × ℝ) := Ioo a y ×ˢ Ioo a y
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv f p.2 * k (p.1 - p.2)) (U ∩ S) := by
      have hf_p2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv f p.2) (U ∩ S) :=
        hf_deriv.comp continuousOn_snd fun p (hp : p ∈ U ∩ S) ↦
          Ioo_subset_Icc_self ⟨hp.1.2.1, hp.1.2.2.trans_le hy.2⟩
      have hk_p : ContinuousOn (fun p : ℝ × ℝ ↦ k (p.1 - p.2)) (U ∩ S) :=
        (continuousOn_biOrderKernelBase_Ioi hβ0).comp
          (continuousOn_fst.sub continuousOn_snd) fun p (hp : p ∈ U ∩ S) ↦ sub_pos.mpr hp.2
      exact hf_p2.mul hk_p
    have hae := hcont.aestronglyMeasurable (μ := volume.prod volume) (hU.inter hS)
    have hprod : μ.prod μ = (volume.prod volume).restrict U := Measure.prod_restrict _ _
    rw [hprod]
    have hae_ind : AEStronglyMeasurable
        (S.indicator (fun p : ℝ × ℝ ↦ deriv f p.2 * k (p.1 - p.2)))
        ((volume.prod volume).restrict U) := by
      rw [aestronglyMeasurable_indicator_iff hS, Measure.restrict_restrict hS, inter_comm]
      exact hae
    refine hae_ind.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, F]
    rw [Set.indicator_apply]
    rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_deriv
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hint_s := integrableOn_biOrderCaputo_of_continuousOn_deriv (a := a) (x := s)
        hα1 hβ0 hβ1 (hf_deriv.mono (Icc_subset_Icc le_rfl (hs.2.le.trans hy.2)))
      have hind : Integrable ((Iio s).indicator (fun t ↦ deriv f t * k (s - t))) μ := by
        rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iio, inter_comm]
        have heq_set : Ioo a y ∩ Iio s = Ioo a s := by
          ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
            fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
        rwa [heq_set]
      refine hind.congr (ae_of_all _ fun t ↦ ?_)
      simp only [Function.uncurry_apply_pair, F, Set.indicator_apply, mem_Iio]
    · have hc_int : Integrable (fun _ : ℝ ↦ M₀ * biOrderKernelAntideriv α β (y - a)) μ :=
        integrableOn_const (by simp [Real.volume_Ioo])
      refine hc_int.mono' hF_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hint_s := integrableOn_biOrderCaputo_of_continuousOn_deriv (a := a) (x := s)
        hα1 hβ0 hβ1 (hf_deriv.mono (Icc_subset_Icc le_rfl (hs.2.le.trans hy.2)))
      have hk_s := integrableOn_biOrderKernelBase_sub_Ioo (α := α) (β := β) (a := a) (x := s)
        hα1 hβ0 hβ1
      have hcongr : (∫ t in Ioo a y, ‖F s t‖) = ∫ t in Ioo a s, ‖deriv f t * k (s - t)‖ := by
        have hind_eq : (fun t : ℝ ↦ ‖F s t‖) =
            (Iio s).indicator (fun t ↦ ‖deriv f t * k (s - t)‖) := by
          ext t; simp only [F, Set.indicator_apply, mem_Iio]; split_ifs <;> simp
        rw [hind_eq, setIntegral_indicator measurableSet_Iio]
        have heq_set : Ioo a y ∩ Iio s = Ioo a s := by
          ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
            fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
        rw [heq_set]
      change ‖∫ t in Ioo a y, ‖F s t‖‖ ≤ M₀ * biOrderKernelAntideriv α β (y - a)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hcongr]
      have h1 : (∫ t in Ioo a s, ‖deriv f t * k (s - t)‖) ≤ ∫ t in Ioo a s, M₀ * k (s - t) := by
        refine setIntegral_mono_on hint_s.norm (hk_s.const_mul M₀) measurableSet_Ioo fun t ht ↦ ?_
        have htX : t ∈ Icc a X := ⟨ht.1.le, (ht.2.trans hs.2).le.trans hy.2⟩
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr ht.2).le)]
        exact mul_le_mul_of_nonneg_right ((hM t htX).trans (le_max_left M 0))
          (biOrderKernelBase_nonneg hβ0 hβ1 (sub_pos.mpr ht.2).le)
      have h2 : (∫ t in Ioo a s, M₀ * k (s - t)) = M₀ * biOrderKernelAntideriv α β (s - a) := by
        rw [integral_const_mul, integral_Ioo_biOrderKernelBase_sub_eq hα0 hα1 hβ0 hβ1 hs.1.le]
      have h3 : biOrderKernelAntideriv α β (s - a) ≤ biOrderKernelAntideriv α β (y - a) :=
        (strictMonoOn_biOrderKernelAntideriv hα0 hα1 hβ0 hβ1).monotoneOn
          (mem_Ici.mpr (sub_nonneg.mpr hs.1.le)) (mem_Ici.mpr (sub_nonneg.mpr hay.le))
          (sub_le_sub_right hs.2.le a)
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 hM₀))
  have hswap := integral_integral_swap hF_int
  have hlhs : (∫ s in Ioo a y, ∫ t in Ioo a y, F s t) =
      ∫ s in a..y, ∫ t in Ioo a s, deriv f t * k (s - t) := by
    rw [intervalIntegral.integral_of_le hay.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hind_eq : F s = (Iio s).indicator (fun t ↦ deriv f t * k (s - t)) := by
      ext t; dsimp only [F]; rw [Set.indicator_apply]; rfl
    rw [hind_eq, setIntegral_indicator measurableSet_Iio]
    have heq_set : Ioo a y ∩ Iio s = Ioo a s := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [heq_set]
  let H : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..(y - t), k u
  have hrhs : (∫ t in Ioo a y, ∫ s in Ioo a y, F s t) = ∫ t in a..y, deriv f t * H t := by
    rw [intervalIntegral.integral_of_le hay.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hind_eq : (fun s : ℝ ↦ F s t) = (Ioi t).indicator (fun s ↦ deriv f t * k (s - t)) := by
      ext s; dsimp only [F]; rw [Set.indicator_apply]; rfl
    rw [hind_eq, setIntegral_indicator measurableSet_Ioi]
    have heq_set : Ioo a y ∩ Ioi t = Ioo t y := by
      ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩,
        fun h ↦ ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
    rw [heq_set, integral_const_mul]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
      intervalIntegral.integral_comp_sub_right k t, sub_self]
  have hk_iv : IntervalIntegrable k volume 0 (y - a) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_nonneg.mpr hay.le)).mpr
      (integrableOn_biOrderKernelBase_Ioo hα1 hβ0 hβ1)
  have hH_cont : ContinuousOn H (Icc a y) := by
    have hprim : ContinuousOn (fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, k u) (Icc 0 (y - a)) := by
      rw [← uIcc_of_le (sub_nonneg.mpr hay.le)]
      exact intervalIntegral.continuousOn_primitive_interval' hk_iv left_mem_uIcc
    exact hprim.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦
      ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 y⟩
  have h_ibp : (∫ t in a..y, (deriv f t * H t - f t * k (y - t))) = f y * H y - f a * H a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hay.le
      ((hf_cont.mono (Icc_subset_Icc le_rfl hy.2)).mul hH_cont) ?_ ?_
    · intro t ht
      have hyt : 0 < y - t := sub_pos.mpr ht.2
      have hk_iv_t : IntervalIntegrable k volume 0 (y - t) :=
        hk_iv.mono_set (by rw [uIcc_of_le hyt.le, uIcc_of_le (sub_nonneg.mpr hay.le)]
                           exact Icc_subset_Icc le_rfl (sub_le_sub_left ht.1.le y))
      have hk_meas : StronglyMeasurableAtFilter k (𝓝 (y - t)) :=
        ⟨Ioi 0, Ioi_mem_nhds hyt,
          ((continuousOn_biOrderKernelBase_Ioi hβ0).aestronglyMeasurable measurableSet_Ioi).mono_set
            Subset.rfl⟩
      have hk_contAt : ContinuousAt k (y - t) :=
        (continuousOn_biOrderKernelBase_Ioi hβ0).continuousAt (Ioi_mem_nhds hyt)
      have hH_deriv : HasDerivAt H (-k (y - t)) t := by
        have hd := (intervalIntegral.integral_hasDerivAt_right hk_iv_t hk_meas hk_contAt).comp t
          ((hasDerivAt_const t y).sub (hasDerivAt_id t))
        change HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(y - s), k u) (-k (y - t)) t
        simpa [Function.comp_def] using hd
      have hf_d : HasDerivAt f (deriv f t) t :=
        (hf_diff t ⟨ht.1, ht.2.trans_le hy.2⟩).hasDerivAt
      simpa [sub_eq_add_neg, mul_neg] using hf_d.mul hH_deriv
    · have h1 : IntervalIntegrable (fun t : ℝ ↦ deriv f t * H t) volume a y :=
        ((hf_deriv.mono (Icc_subset_Icc le_rfl hy.2)).mul hH_cont).intervalIntegrable_of_Icc hay.le
      have h2 : IntervalIntegrable (fun t : ℝ ↦ f t * k (y - t)) volume a y :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hay.le).mpr
          (integrableOn_biOrderRL_of_continuousOn hα1 hβ0 hβ1
            (hf_cont.mono (Icc_subset_Icc le_rfl hy.2)))
      exact h1.sub h2
  have hHy : H y = 0 := by simp [H]
  have hHa : H a = ∫ s in a..y, k (s - a) := by
    dsimp only [H]
    rw [intervalIntegral.integral_comp_sub_right k a, sub_self]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ deriv f t * H t) volume a y :=
    ((hf_deriv.mono (Icc_subset_Icc le_rfl hy.2)).mul hH_cont).intervalIntegrable_of_Icc hay.le
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ f t * k (y - t)) volume a y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hay.le).mpr
      (integrableOn_biOrderRL_of_continuousOn hα1 hβ0 hβ1
        (hf_cont.mono (Icc_subset_Icc le_rfl hy.2)))
  rw [intervalIntegral.integral_sub hint1 hint2, hHy, mul_zero, zero_sub, hHa] at h_ibp
  have hrl_eq : (∫ t in Ioo a y, f t * k (y - t)) = ∫ t in a..y, f t * k (y - t) := by
    rw [intervalIntegral.integral_of_le hay.le, integral_Ioc_eq_integral_Ioo]
  rw [hrl_eq]
  linarith [hlhs, hrhs, hswap, h_ibp]

/-- Derivative of the Riemann–Liouville-type convolution integral on $(a, X)$ for
$\alpha, \beta \in (0, 1)$, $f \in C([a, X])$ differentiable on $(a, X)$ with continuous
derivative on $[a, X]$. -/
theorem hasDerivAt_integral_biOrderKernelBase {α β a X x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : x ∈ Ioo a X) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a X))
    (hf_diff : ∀ t ∈ Ioo a X, DifferentiableAt ℝ f t)
    (hf_deriv : ContinuousOn (deriv f) (Icc a X)) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t * biOrderKernelBase α β (y - t))
      ((∫ t in Ioo a x, deriv f t * biOrderKernelBase α β (x - t)) +
        f a * biOrderKernelBase α β (x - a)) x := by
  let g : ℝ → ℝ := fun s ↦ ∫ t in Ioo a s, deriv f t * biOrderKernelBase α β (s - t)
  let h : ℝ → ℝ := fun s ↦ biOrderKernelBase α β (s - a)
  let R : ℝ → ℝ := fun y ↦ (∫ s in a..y, g s) + f a * ∫ s in a..y, h s
  have hg_cont : ContinuousOn g (Icc a X) := by
    have hcap := continuousOn_biOrderCaputo (fun _ ↦ 1) hα0 hα1 hβ0 hβ1 hf_deriv
    have hne : biOrderPrefactor (fun _ ↦ 1) α β ≠ 0 := by
      rw [biOrderPrefactor_def]
      exact div_ne_zero (div_ne_zero one_ne_zero (sub_pos.mpr hβ1).ne')
        (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have heq : g = fun s ↦ (biOrderPrefactor (fun _ ↦ 1) α β)⁻¹ *
        biOrderCaputo (fun _ ↦ 1) α β a f s := by
      ext s; rw [biOrderCaputo_def, inv_mul_cancel_left₀ hne]
    rw [heq]
    exact continuousOn_const.mul hcap
  have hg_int : IntervalIntegrable g volume a x :=
    (hg_cont.mono (Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 x) :=
    ⟨Ioo a X, Ioo_mem_nhds hx.1 hx.2,
      ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mono_set
        Subset.rfl⟩
  have hg_contAt : ContinuousAt g x := hg_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hd_g : HasDerivAt (fun y ↦ ∫ s in a..y, g s) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_contAt
  have hh_int : IntervalIntegrable h volume a x := by
    have hk := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hx.1).le).mpr
      (integrableOn_biOrderKernelBase_Ioo (α := α) (β := β) (T := x - a) hα1 hβ0 hβ1)
    simpa only [zero_add, sub_add_cancel] using hk.comp_sub_right a
  have hh_cont : ContinuousOn h (Ioi a) :=
    (continuousOn_biOrderKernelBase_Ioi hβ0).comp
      (continuousOn_id.sub continuousOn_const) fun s hs ↦ sub_pos.mpr (mem_Ioi.mp hs)
  have hh_meas : StronglyMeasurableAtFilter h (𝓝 x) :=
    ⟨Ioi a, Ioi_mem_nhds hx.1,
      (hh_cont.aestronglyMeasurable measurableSet_Ioi).mono_set Subset.rfl⟩
  have hh_contAt : ContinuousAt h x := hh_cont.continuousAt (Ioi_mem_nhds hx.1)
  have hd_h : HasDerivAt (fun y ↦ ∫ s in a..y, h s) (h x) x :=
    intervalIntegral.integral_hasDerivAt_right hh_int hh_meas hh_contAt
  have hd_R : HasDerivAt R (g x + f a * h x) x := hd_g.add (hd_h.const_mul (f a))
  refine hd_R.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact integral_Ioo_f_mul_biOrderKernelBase_eq hα0 hα1 hβ0 hβ1 (Ioo_subset_Icc_self hy)
    hf_cont hf_diff hf_deriv

/-- Repaired $AC$–$AR$ differential bridge: for $\alpha, \beta \in (0, 1)$, $x \in (a, X)$,
and $f \in C([a, X])$ differentiable on $(a, X)$ with continuous derivative on $[a, X]$,
$$({}_a^{AC} D_x^{\alpha,\beta} f)(x) = ({}_a^{AR} D_x^{\alpha,\beta} f)(x) -
f(a)\,K_{\alpha,\beta}(x - a).$$ -/
theorem biOrderCaputo_eq_biOrderRL_sub (A : ℝ → ℝ) {α β a X x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : x ∈ Ioo a X) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a X))
    (hf_diff : ∀ t ∈ Ioo a X, DifferentiableAt ℝ f t)
    (hf_deriv : ContinuousOn (deriv f) (Icc a X)) :
    biOrderCaputo A α β a f x =
      biOrderRL A α β a f x - f a * biOrderKernel A α β (x - a) := by
  have hd := (hasDerivAt_integral_biOrderKernelBase hα0 hα1 hβ0 hβ1 hx hf_cont hf_diff
    hf_deriv).deriv
  rw [biOrderRL_def, hd, mul_add, mul_left_comm (biOrderPrefactor A α β),
    ← biOrderCaputo_def, ← biOrderKernel_def]
  ring

/-! ### Strict Antitonicity of $E_\beta(-\xi)$ and Bridge Counterexample -/

private lemma strictAntiOn_mittagLeffler_self_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (fun ξ : ℝ ↦ Real.mittagLeffler β β (-ξ)) (Ici 0) := by
  have hpos : ∀ {x y : ℝ}, 0 < x → x < y →
      Real.mittagLeffler β β (-y) < Real.mittagLeffler β β (-x) := by
    intro x y hx hxy
    have hy : 0 < y := hx.trans hxy
    rw [Real.mittagLeffler_self_neg_eq_integral_stableSubDensity hβ0 hβ1 hx,
      Real.mittagLeffler_self_neg_eq_integral_stableSubDensity hβ0 hβ1 hy]
    have hint : ∀ z > 0, IntegrableOn
        (fun u : ℝ ↦ Real.exp (-z * u) * ProbabilityTheory.stableSubDensity (2 * β) u 1)
        (Ioi 0) := fun z hz ↦ by
      by_contra hnot
      have h0 : (∫ u in Ioi (0 : ℝ),
          Real.exp (-z * u) * ProbabilityTheory.stableSubDensity (2 * β) u 1) = 0 :=
        integral_undef hnot
      have hpos_val := Real.mittagLeffler_neg_pos hβ0 hβ1.le le_rfl hz.le
      rw [Real.mittagLeffler_self_neg_eq_integral_stableSubDensity hβ0 hβ1 hz, h0] at hpos_val
      exact lt_irrefl 0 hpos_val
    have hsub_int : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-x * u) * ProbabilityTheory.stableSubDensity (2 * β) u 1 -
          Real.exp (-y * u) * ProbabilityTheory.stableSubDensity (2 * β) u 1) (Ioi 0) :=
      (hint x hx).sub (hint y hy)
    have hdiff_pos : 0 < ∫ u in Ioi (0 : ℝ),
        (Real.exp (-x * u) * ProbabilityTheory.stableSubDensity (2 * β) u 1 -
          Real.exp (-y * u) * ProbabilityTheory.stableSubDensity (2 * β) u 1) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ hsub_int]
      · refine lt_of_lt_of_le (by simp [Real.volume_Ioi] : 0 < volume (Ioi (0 : ℝ)))
          (measure_mono fun u hu ↦ ⟨?_, hu⟩)
        have hsd : 0 < ProbabilityTheory.stableSubDensity (2 * β) u 1 :=
          (ProbabilityTheory.stableSubDensity_pos_iff (α := 2 * β)
            (by linarith) (by linarith) (mem_Ioi.mp hu)).mpr one_pos
        have hexp : Real.exp (-y * u) < Real.exp (-x * u) :=
          Real.exp_lt_exp.mpr (by nlinarith [hxy, mem_Ioi.mp hu])
        exact sub_ne_zero.mpr (mul_lt_mul_of_pos_right hexp hsd).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hsd := ProbabilityTheory.stableSubDensity_nonneg (2 * β) u 1
        have hexp : Real.exp (-y * u) ≤ Real.exp (-x * u) :=
          Real.exp_le_exp.mpr (by nlinarith [hxy, (mem_Ioi.mp hu).le])
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hexp hsd)
    have hsub := integral_sub (hint x hx) (hint y hy)
    linarith
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hxpos
  · have hz : Real.mittagLeffler β β (-y) < Real.mittagLeffler β β (-(y / 2)) :=
      hpos (half_pos hxy) (half_lt_self hxy)
    have h0 : Real.mittagLeffler β β (-(y / 2)) ≤ Real.mittagLeffler β β (-0) :=
      Real.antitoneOn_mittagLeffler_neg hβ0 hβ1.le le_rfl (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (half_pos hxy).le) (half_pos hxy).le
    exact hz.trans_le h0
  · exact hpos hxpos hxy

/-- Strict antitonicity of $\xi \mapsto E_\beta(-\xi)$ on $[0, \infty)$ for
$0 < \beta < 1$. -/
theorem strictAntiOn_mittagLefflerOne_neg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (fun ξ : ℝ ↦ Real.mittagLefflerOne β (-ξ)) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def,
    Real.mittagLeffler_eq_integral_beta hβ0 hβ1 (-x),
    Real.mittagLeffler_eq_integral_beta hβ0 hβ1 (-y),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hG_pos : 0 < (Real.Gamma (1 - β))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1))
  have hint : ∀ z ≥ 0, IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * Real.mittagLeffler β β (-z * s ^ β)) (Ioo 0 1) := by
    intro z hz
    have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (β - 1) * (1 - s) ^ ((1 - β) - 1)) (Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hβ0, sub_pos.mpr hβ1⟩
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
        (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * Real.mittagLeffler β β (-z * s ^ β))
        (volume.restrict (Ioo 0 1)) := by
      refine (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
        (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')).mul
        ((Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')))).aestronglyMeasurable measurableSet_Ioo
    refine hbase.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hml := Real.abs_mittagLeffler_self_neg_le_one hβ0 hβ1.le
      (mul_nonneg hz (Real.rpow_nonneg hs.1.le β))
    rw [← neg_mul] at hml
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), Real.norm_eq_abs]
    calc (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * |Real.mittagLeffler β β (-z * s ^ β)|
        ≤ (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * 1 :=
          mul_le_mul_of_nonneg_left hml (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (Real.rpow_nonneg hs.1.le _))
      _ = s ^ (β - 1) * (1 - s) ^ (1 - β - 1) := by ring
  have hsub_int : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * Real.mittagLeffler β β (-x * s ^ β) -
        (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * Real.mittagLeffler β β (-y * s ^ β)) (Ioo 0 1) :=
    (hint x (mem_Ici.mp hx)).sub (hint y (mem_Ici.mp hy))
  have hdiff_pos : 0 < ∫ s in Ioo (0 : ℝ) 1,
      ((1 - s) ^ (1 - β - 1) * s ^ (β - 1) * Real.mittagLeffler β β (-x * s ^ β) -
        (1 - s) ^ (1 - β - 1) * s ^ (β - 1) * Real.mittagLeffler β β (-y * s ^ β)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hsub_int]
    · refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num : 0 < volume (Ioo (0 : ℝ) 1))
        (measure_mono fun s hs ↦ ⟨?_, hs⟩)
      have hw : 0 < (1 - s) ^ (1 - β - 1) * s ^ (β - 1) :=
        mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) (Real.rpow_pos_of_pos hs.1 _)
      have hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs.1 β
      have hml_lt : Real.mittagLeffler β β (-y * s ^ β) <
          Real.mittagLeffler β β (-x * s ^ β) := by
        rw [neg_mul, neg_mul]
        exact strictAntiOn_mittagLeffler_self_neg hβ0 hβ1
          (mem_Ici.mpr (mul_nonneg (mem_Ici.mp hx) hsβ.le))
          (mem_Ici.mpr (mul_nonneg (mem_Ici.mp hy) hsβ.le))
          (mul_lt_mul_of_pos_right hxy hsβ)
      exact sub_ne_zero.mpr (mul_lt_mul_of_pos_left hml_lt hw).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hw : 0 ≤ (1 - s) ^ (1 - β - 1) * s ^ (β - 1) :=
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (Real.rpow_nonneg hs.1.le _)
      have hsβ : 0 ≤ s ^ β := Real.rpow_nonneg hs.1.le β
      have hml_le : Real.mittagLeffler β β (-y * s ^ β) ≤
          Real.mittagLeffler β β (-x * s ^ β) := by
        rw [neg_mul, neg_mul]
        exact Real.antitoneOn_mittagLeffler_neg hβ0 hβ1.le le_rfl
          (mem_Ici.mpr (mul_nonneg (mem_Ici.mp hx) hsβ))
          (mem_Ici.mpr (mul_nonneg (mem_Ici.mp hy) hsβ))
          (mul_le_mul_of_nonneg_right hxy.le hsβ)
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hml_le hw)
  have hsub := integral_sub (hint x (mem_Ici.mp hx)) (hint y (mem_Ici.mp hy))
  exact mul_lt_mul_of_pos_left (by linarith) hG_pos

/-- Counterexample disproving the $AC$–$AR$ bridge formula omitting $\beta / (1 - \beta)$ inside
the Mittag-Leffler argument at $A \equiv 1$, $\alpha = 1/2$, $\beta = 1/3$, $f \equiv 1$, and
$t = 1$. -/
theorem not_biOrderCaputo_eq_paper_thm2 :
    let A : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 1
    biOrderCaputo A (1 / 2) (1 / 3) 0 f 1 ≠
      -(biOrderPrefactor A (1 / 2) (1 / 3) * f 0 * (1 : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.mittagLefflerOne (1 / 3) (-(1 : ℝ) ^ ((1 / 3 : ℝ) + 1 / 2))) +
        biOrderRL A (1 / 2) (1 / 3) 0 f 1 := by
  intro A f heq
  have hbridge := biOrderCaputo_eq_biOrderRL_sub A (a := 0) (X := 2) (x := 1) (f := f)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
    continuousOn_const
    (fun t _ ↦ differentiableAt_const (1 : ℝ))
    (by
      have h0 : deriv f = 0 := by ext s; exact deriv_const s (1 : ℝ)
      rw [h0]
      exact continuousOn_const)
  rw [sub_zero, biOrderKernel_def, biOrderKernelBase_def, Real.one_rpow, Real.one_rpow,
    one_mul] at hbridge
  have hml_eq : Real.mittagLefflerOne (1 / 3) (-(1 : ℝ) ^ ((1 / 3 : ℝ) + 1 / 2)) =
      Real.mittagLefflerOne (1 / 3) (-(1 / 2 : ℝ)) := by
    have hpref_ne : biOrderPrefactor A (1 / 2) (1 / 3) ≠ 0 := by
      rw [biOrderPrefactor_def]
      exact div_ne_zero (div_ne_zero one_ne_zero (by norm_num))
        (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h1 : biOrderPrefactor A (1 / 2) (1 / 3) *
        Real.mittagLefflerOne (1 / 3) (-(1 : ℝ) ^ ((1 / 3 : ℝ) + 1 / 2)) =
        biOrderPrefactor A (1 / 2) (1 / 3) * Real.mittagLefflerOne (1 / 3) (-(1 / 2 : ℝ)) := by
      have hf0' : f 0 = 1 := rfl
      rw [one_mul, show -((1 / 3 : ℝ) / (1 - 1 / 3)) * 1 = -(1 / 2 : ℝ) by norm_num] at hbridge
      rw [hf0', mul_one, Real.one_rpow, mul_one] at heq
      linarith
    exact mul_left_cancel₀ hpref_ne h1
  have hml_lt : Real.mittagLefflerOne (1 / 3) (-1) <
      Real.mittagLefflerOne (1 / 3) (-(1 / 2 : ℝ)) :=
    strictAntiOn_mittagLefflerOne_neg (by norm_num) (by norm_num)
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
  rw [Real.one_rpow] at hml_eq
  linarith

end Papers.arxiv_1604_05184
