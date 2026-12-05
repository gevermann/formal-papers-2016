module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Matabuena and Rosana Rodríguez-López, "A new approach to predict changes in physical
condition: A new extension of the classical Banister model", arXiv:1612.08591v1 (2016-12-24),
https://arxiv.org/abs/1612.08591. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.IntegralEquation.Volterra.WeightedTail
public import Papers.arxiv_1612_08591.ThreeDelayModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1612_08591.DampedHelpers

/-!
# Integro-Differential Banister Model

Formalization of Section 3.2 (lines 299–395) of Matabuena and Rodríguez-López
(arXiv:1612.08591v1): the linear Volterra integro-differential equation Eq. (6), finite-memory
kernel condition $\delta(t, s) = 0$ for $s < t - 4$, global and step-interval
variation-of-constants equivalences, global existence and uniqueness on $[0, \infty)$ via Fubini
reduction to `PaperLib.MeasureTheory.IsScalarVolterraSolOn`, the discrete double-sum
approximations and compact-lag Fubini regrouping chain (lines 316–362), the step recurrence
Eq. (7) with weights `(0.5, 0.3, 0.2)`, exact bridge to
`Papers.arxiv_1612_08591.threeDelayDiscreteStep` (Eq. (5)), and nontrivial intended-domain
witness.

## Main declarations

* Integro-differential Banister equation Eq. (6):
  `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol`,
  `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_def`,
  `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_iff`,
  `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol.continuousOn`,
  `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol.hasDerivWithinAt`,
  `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol.hasDerivAt`,
  `Papers.arxiv_1612_08591.HasCompactLagKernel`,
  `Papers.arxiv_1612_08591.hasCompactLagKernel_def`,
  `Papers.arxiv_1612_08591.hasCompactLagKernel_iff`.
* Variation-of-constants and Volterra bridge:
  `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_iff_global_integral`,
  `Papers.arxiv_1612_08591.integroDiffBanister_eq_global_integral_of_zero`,
  `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_iff_step_integral`,
  `Papers.arxiv_1612_08591.integroDiffBanister_step_eq_of_isIntegroDiffBanisterSol`,
  `Papers.arxiv_1612_08591.integroDiffVolterraKernel`,
  `Papers.arxiv_1612_08591.integroDiffVolterraForcing`,
  `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_iff_isScalarVolterraSolOn`,
  `Papers.arxiv_1612_08591.existsUnique_isIntegroDiffBanisterSol`.
* Discrete double-sum formulation and Eq. (7):
  `Papers.arxiv_1612_08591.integroDiffDiscreteStep`,
  `Papers.arxiv_1612_08591.integroDiffDiscreteSum`,
  `Papers.arxiv_1612_08591.integroDiffDiscreteDoubleSum`,
  `Papers.arxiv_1612_08591.integroDiffDiscrete_sum_eq_line324`,
  `Papers.arxiv_1612_08591.HasThreeTapLag`,
  `Papers.arxiv_1612_08591.integroDiffDiscrete_sum_eq_line340`,
  `Papers.arxiv_1612_08591.integroDiffDiscrete_sum_eq_line357`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsStep`,
  `Papers.arxiv_1612_08591.integroDiffFixedKernel`,
  `Papers.arxiv_1612_08591.integroDiffFixedKernel_def`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq_def`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq_of_nonpos`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq_eq_step`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsStep_eq_threeDelayDiscreteStep`,
  `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq_eq_threeDelayDiscrete`.
* Intended-domain witness:
  `Papers.arxiv_1612_08591.exists_nontrivial_integroDiffBanisterSol_witness`.

## Source correspondence

* Section 3.2 (lines 299–395) of `Banister_AMC.tex` (`arXiv:1612.08591v1`):
  - Eq. (6) (line 302) and line 305: `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol`,
    `Papers.arxiv_1612_08591.HasCompactLagKernel`.
  - Lines 309–311: `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_iff_global_integral`,
    `Papers.arxiv_1612_08591.integroDiffBanister_eq_global_integral_of_zero`.
  - Lines 316–325: `Papers.arxiv_1612_08591.integroDiffDiscreteSum`,
    `Papers.arxiv_1612_08591.integroDiffDiscreteDoubleSum`,
    `Papers.arxiv_1612_08591.integroDiffDiscrete_sum_eq_line324`.
  - Lines 327–362: `Papers.arxiv_1612_08591.HasThreeTapLag`,
    `Papers.arxiv_1612_08591.integroDiffDiscrete_sum_eq_line340`,
    `Papers.arxiv_1612_08591.integroDiffDiscrete_sum_eq_line357`.
  - Lines 370–375: `Papers.arxiv_1612_08591.isIntegroDiffBanisterSol_iff_step_integral`,
    `Papers.arxiv_1612_08591.integroDiffBanister_step_eq_of_isIntegroDiffBanisterSol`,
    `Papers.arxiv_1612_08591.integroDiffIntegralStep`,
    `Papers.arxiv_1612_08591.integroDiffDiscreteStep`.
  - Lines 378–394 and Eq. (7): `Papers.arxiv_1612_08591.integroDiffFixedKernel`,
    `Papers.arxiv_1612_08591.integroDiffDiscreteStep_fixedKernel_eq`,
    `Papers.arxiv_1612_08591.integroDiffFixedWeightsStep`,
    `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq`,
    `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq_eq_step`,
    `Papers.arxiv_1612_08591.integroDiffFixedWeightsStep_eq_threeDelayDiscreteStep`,
    `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq_eq_threeDelayDiscrete`.

## Formalization notes

* Index-boundary conventions for lines 320–390: lines 320–360 match unconditionally when $n \ge 4$
  once $w(0) = 0$ and $g(0) = 0$, while lines 378–394 match
  `Papers.arxiv_1612_08591.threeDelayDiscreteStep` with zero non-positive extension $g(j) = 0$
  for $j \le 0$.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology Interval

namespace Papers.arxiv_1612_08591

section IntegroDiffODE

/-- A function $g \colon \mathbb{R} \to \mathbb{R}$ solves the integro-differential Banister
equation
$$g'(t) = -\frac{1}{\tau_1} g(t) + \tau_5 \int_0^t \delta(t, s) g(s)\,\mathrm{d}s + w(t)$$
on $[0, \infty)$ when $\tau_1 \neq 0$, $g$ is continuous on $[0, \infty)$, and $g$ satisfies the
derivative equation within $[0, \infty)$ at every $t \ge 0$. -/
def IsIntegroDiffBanisterSol (τ₁ τ₅ : ℝ) (δ : ℝ → ℝ → ℝ) (w g : ℝ → ℝ) : Prop :=
  τ₁ ≠ 0 ∧ ContinuousOn g (Ici 0) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt g
      (-(1 / τ₁) * g t + (τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) + w t) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol`. -/
lemma isIntegroDiffBanisterSol_def (τ₁ τ₅ : ℝ) (δ : ℝ → ℝ → ℝ) (w g : ℝ → ℝ) :
    IsIntegroDiffBanisterSol τ₁ τ₅ δ w g =
      (τ₁ ≠ 0 ∧ ContinuousOn g (Ici 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt g
          (-(1 / τ₁) * g t + (τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) + w t) (Ici 0) t) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol`. -/
@[simp, grind =]
lemma isIntegroDiffBanisterSol_iff (τ₁ τ₅ : ℝ) (δ : ℝ → ℝ → ℝ) (w g : ℝ → ℝ) :
    IsIntegroDiffBanisterSol τ₁ τ₅ δ w g ↔ τ₁ ≠ 0 ∧ ContinuousOn g (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt g
        (-(1 / τ₁) * g t + (τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) + w t) (Ici 0) t := Iff.rfl

/-- Nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsIntegroDiffBanisterSol`. -/
lemma IsIntegroDiffBanisterSol.tau₁_ne_zero {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hg : IsIntegroDiffBanisterSol τ₁ τ₅ δ w g) : τ₁ ≠ 0 := hg.1

/-- Continuity on $[0, \infty)$ of an integro-differential Banister solution. -/
lemma IsIntegroDiffBanisterSol.continuousOn {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hg : IsIntegroDiffBanisterSol τ₁ τ₅ δ w g) : ContinuousOn g (Ici 0) := hg.2.1

/-- Forward derivative within $[0, \infty)$ of an integro-differential Banister solution. -/
lemma IsIntegroDiffBanisterSol.hasDerivWithinAt {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hg : IsIntegroDiffBanisterSol τ₁ τ₅ δ w g) :
    ∀ t ∈ Ici 0, HasDerivWithinAt g
      (-(1 / τ₁) * g t + (τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) + w t) (Ici 0) t := hg.2.2

/-- Two-sided derivative of an integro-differential Banister solution at every $t > 0$. -/
theorem IsIntegroDiffBanisterSol.hasDerivAt {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hg : IsIntegroDiffBanisterSol τ₁ τ₅ δ w g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (-(1 / τ₁) * g t + (τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) + w t) t :=
  (hg.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Finite-memory kernel condition: $\delta(t, s) = 0$ whenever $s < t - 4$. -/
def HasCompactLagKernel (δ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t s : ℝ, s < t - 4 → δ t s = 0

/-- Definitional unfolding of `Papers.arxiv_1612_08591.HasCompactLagKernel`. -/
lemma hasCompactLagKernel_def (δ : ℝ → ℝ → ℝ) :
    HasCompactLagKernel δ = (∀ t s : ℝ, s < t - 4 → δ t s = 0) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.HasCompactLagKernel`. -/
@[simp, grind =]
lemma hasCompactLagKernel_iff (δ : ℝ → ℝ → ℝ) :
    HasCompactLagKernel δ ↔ ∀ t s : ℝ, s < t - 4 → δ t s = 0 := Iff.rfl

private lemma continuousOn_integroDiff_integral {δ : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, δ t s * g s) (Ici 0) := by
  intro t₀ ht₀
  have hsub : Icc (0 : ℝ) (t₀ + 1) ⊆ Ici 0 := Icc_subset_Ici_self
  have hprod : ContinuousOn (fun p : ℝ × ℝ ↦ δ p.1 p.2 * g p.2)
      (Icc 0 (t₀ + 1) ×ˢ Icc 0 (t₀ + 1)) :=
    (hδ.mono (Set.prod_mono hsub hsub)).mul
      (hg.comp continuousOn_snd fun _ hp ↦ hsub hp.2)
  have hcont_Icc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, δ t s * g s) (Icc 0 (t₀ + 1)) := by
    have hb : (0 : ℝ) ≤ t₀ + 1 := by linarith [show (0 : ℝ) ≤ t₀ from ht₀]
    let proj := Set.projIcc (0 : ℝ) (t₀ + 1) hb
    let H : ℝ → ℝ → ℝ := fun t s ↦ δ (proj t) (proj s) * g (proj s)
    have hmap : Continuous (fun p : ℝ × ℝ ↦ ((proj p.1 : ℝ), (proj p.2 : ℝ))) := by fun_prop
    have hH : Continuous H.uncurry :=
      hprod.comp_continuous hmap fun p ↦ ⟨(proj p.1).2, (proj p.2).2⟩
    have hc : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, H t s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_id
    refine hc.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (0 : ℝ) (t₀ + 1) := uIcc_subset_Icc ⟨le_rfl, hb⟩ ht hs
    have hpt : (proj t : ℝ) = t := by simp [proj, Set.projIcc_of_mem hb ht]
    have hps : (proj s : ℝ) = s := by simp [proj, Set.projIcc_of_mem hb hs_mem]
    simp only [H, hpt, hps]
  exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

private lemma continuousOn_integroDiff_forcing {τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun t ↦ w t + τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) (Ici 0) :=
  hw.add (continuousOn_const.mul (continuousOn_integroDiff_integral hδ hg))

private lemma integroDiff_rhs_eq {τ₁ τ₅ : ℝ} (δ : ℝ → ℝ → ℝ) (w g : ℝ → ℝ) (t : ℝ) :
    -(1 / τ₁) * g t + (τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) + w t =
      -(1 / τ₁) * g t + (w t + τ₅ * ∫ s in (0 : ℝ)..t, δ t s * g s) := by ring

/-- **Global variation-of-constants equivalence for the integro-differential Banister equation**:
for $\tau_1 \neq 0$, jointly continuous $\delta$ on $[0, \infty)^2$, continuous $w$ on
$[0, \infty)$, and continuous $g$ on $[0, \infty)$, $g$ solves the integro-differential equation
iff
$$g(t) = g(0) e^{-\frac{1}{\tau_1} t} +
  \int_0^t \left[w(u) + \tau_5 \int_0^u \delta(u, s) g(s)\,\mathrm{d}s\right]
  e^{-\frac{1}{\tau_1}(t - u)}\,\mathrm{d}u \quad (t \ge 0).$$ -/
theorem isIntegroDiffBanisterSol_iff_global_integral {τ₁ τ₅ : ℝ} (hτ₁ : τ₁ ≠ 0)
    {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0))
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    IsIntegroDiffBanisterSol τ₁ τ₅ δ w g ↔
      ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
        ∫ u in (0 : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
          Real.exp (-(1 / τ₁) * (t - u)) := by
  have hF := continuousOn_integroDiff_forcing (τ₅ := τ₅) hδ hw hg
  constructor
  · intro hsol t ht
    have hsub := intervalIntegral_damped_sub_eq ht le_rfl
      (hF.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self) fun s hs ↦ by
        simpa only [integroDiff_rhs_eq] using hsol.hasDerivWithinAt s hs
    simpa using intervalIntegral_damped_eq_of_sub hsub
  · intro hint
    refine ⟨hτ₁, hg, fun t ht ↦ ?_⟩
    simpa only [integroDiff_rhs_eq] using hasDerivWithinAt_of_global_damped_integral hF hint ht

/-- Global integral form of the integro-differential Banister equation when $g(0) = 0$. -/
theorem integroDiffBanister_eq_global_integral_of_zero {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hsol : IsIntegroDiffBanisterSol τ₁ τ₅ δ w g) (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    g t = ∫ u in (0 : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
      Real.exp (-(1 / τ₁) * (t - u)) := by
  rw [(isIntegroDiffBanisterSol_iff_global_integral hsol.tau₁_ne_zero hδ hw
    hsol.continuousOn).mp hsol t ht, hg0, zero_mul, zero_add]

/-- **Step-interval integral equivalence for the integro-differential Banister equation**: for
$\tau_1 \neq 0$, jointly continuous $\delta$ on $[0, \infty)^2$, continuous $w$ on $[0, \infty)$,
and continuous $g$ on $[0, \infty)$, $g$ solves the integro-differential equation iff for every
$k \in \mathbb{N}$ and $t \in (k, k + 1]$,
$$g(t) = g(k) e^{-\frac{1}{\tau_1}(t - k)} +
  \int_k^t \left[w(u) + \tau_5 \int_0^u \delta(u, s) g(s)\,\mathrm{d}s\right]
  e^{-\frac{1}{\tau_1}(t - u)}\,\mathrm{d}u.$$ -/
theorem isIntegroDiffBanisterSol_iff_step_integral {τ₁ τ₅ : ℝ} (hτ₁ : τ₁ ≠ 0)
    {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0))
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    IsIntegroDiffBanisterSol τ₁ τ₅ δ w g ↔
      ∀ k : ℕ, ∀ t ∈ Ioc (k : ℝ) ((k : ℝ) + 1),
        g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
          ∫ u in (k : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
            Real.exp (-(1 / τ₁) * (t - u)) := by
  have hF := continuousOn_integroDiff_forcing (τ₅ := τ₅) hδ hw hg
  constructor
  · intro hsol k t ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsub : Icc (k : ℝ) t ⊆ Ici 0 := fun s hs ↦ hk0.trans hs.1
    have hd := intervalIntegral_damped_sub_eq ht.1.le hk0 (hF.mono hsub) (hg.mono hsub)
      fun s hs ↦ by simpa only [integroDiff_rhs_eq] using hsol.hasDerivWithinAt s hs
    exact intervalIntegral_damped_eq_of_sub hd
  · intro hstep
    have hstep_Icc : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * t) - g k * Real.exp ((1 / τ₁) * k) =
          ∫ u in (k : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
            Real.exp ((1 / τ₁) * u) := by
      intro k t ht
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp
      · have hmul := congrArg (· * Real.exp ((1 / τ₁) * t)) (hstep k t ⟨hlt, ht.2⟩)
        rw [add_mul, mul_assoc (g k), ← Real.exp_add,
          show -(1 / τ₁) * (t - k) + (1 / τ₁) * t = (1 / τ₁) * k by ring,
          ← intervalIntegral.integral_mul_const] at hmul
        refine sub_eq_iff_eq_add'.mpr (hmul.trans (congrArg (g k * Real.exp ((1 / τ₁) * k) + ·)
          (intervalIntegral.integral_congr fun u _ ↦ ?_)))
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    have hglobal_k : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * t) = g 0 +
          ∫ u in (0 : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
            Real.exp ((1 / τ₁) * u) := by
      intro k
      induction k with
      | zero =>
        intro t ht
        simpa using (sub_eq_iff_eq_add'.mp (hstep_Icc 0 t (by simpa using ht)))
      | succ k ih =>
        intro t ht
        have hk_mem : ((k : ℝ) + 1) ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], le_rfl⟩
        have ih_top := ih ((k : ℝ) + 1) hk_mem
        have hk_succ : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        have ht' : t ∈ Icc ((k : ℝ) + 1) (((k : ℝ) + 1) + 1) := by simpa only [hk_succ] using ht
        have hstep_next := hstep_Icc (k + 1) t ht
        rw [hk_succ] at hstep_next
        have hcomb : ContinuousOn (fun u ↦ (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
            Real.exp ((1 / τ₁) * u)) (Ici 0) :=
          hF.mul (Continuous.continuousOn (by fun_prop))
        have hsub1 : uIcc (0 : ℝ) ((k : ℝ) + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k])]; exact Icc_subset_Ici_self
        have hsub2 : uIcc ((k : ℝ) + 1) t ⊆ Ici 0 := by
          rw [uIcc_of_le ht'.1]
          exact fun u hu ↦
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) ≤ (k : ℝ) + 1).trans hu.1
        have hint1 : IntervalIntegrable
            (fun u ↦ (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) * Real.exp ((1 / τ₁) * u))
            volume 0 ((k : ℝ) + 1) := (hcomb.mono hsub1).intervalIntegrable
        have hint2 : IntervalIntegrable
            (fun u ↦ (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) * Real.exp ((1 / τ₁) * u))
            volume ((k : ℝ) + 1) t := (hcomb.mono hsub2).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        linarith
    have hint_all : ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
        ∫ u in (0 : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
          Real.exp (-(1 / τ₁) * (t - u)) := by
      intro t ht
      let k : ℕ := Nat.floor t
      have hk_mem : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
      have hsub := hglobal_k k t hk_mem
      have hsub' : g t * Real.exp ((1 / τ₁) * (t - 0)) - g 0 =
          ∫ u in (0 : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
            Real.exp ((1 / τ₁) * (u - 0)) := by
        simpa using sub_eq_iff_eq_add'.mpr hsub
      simpa using intervalIntegral_damped_eq_of_sub hsub'
    exact (isIntegroDiffBanisterSol_iff_global_integral hτ₁ hδ hw hg).mpr hint_all

/-- Step-interval solution formula for the integro-differential Banister equation. -/
theorem integroDiffBanister_step_eq_of_isIntegroDiffBanisterSol {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ}
    {w g : ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hsol : IsIntegroDiffBanisterSol τ₁ τ₅ δ w g) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (k : ℝ) ((k : ℝ) + 1)) :
    g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
      ∫ u in (k : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
        Real.exp (-(1 / τ₁) * (t - u)) :=
  (isIntegroDiffBanisterSol_iff_step_integral hsol.tau₁_ne_zero hδ hw
    hsol.continuousOn).mp hsol k t ht

end IntegroDiffODE

section VolterraWellPosedness

/-- Second-kind Volterra kernel induced by variation of constants and Fubini interchange (for
$\tau_1 \neq 0$):
$$K(t, s) = -\tau_5 \int_s^t \delta(u, s) e^{-\frac{1}{\tau_1}(t - u)}\,\mathrm{d}u.$$ -/
noncomputable def integroDiffVolterraKernel (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    (δ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  -τ₅ * ∫ u in s..t, δ u s * Real.exp (-(1 / τ₁) * (t - u))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffVolterraKernel`. -/
lemma integroDiffVolterraKernel_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℝ → ℝ → ℝ)
    (t s : ℝ) :
    integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ t s =
      -τ₅ * ∫ u in s..t, δ u s * Real.exp (-(1 / τ₁) * (t - u)) := rfl

/-- Volterra forcing function induced by $\tau_1 \neq 0$, initial condition $g_0$, and training
load $w$:
$$F(t) = g_0 e^{-\frac{1}{\tau_1} t} + \int_0^t w(u) e^{-\frac{1}{\tau_1}(t - u)}\,\mathrm{d}u.$$ -/
noncomputable def integroDiffVolterraForcing (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (g₀ : ℝ)
    (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  g₀ * Real.exp (-(1 / τ₁) * t) + ∫ u in (0 : ℝ)..t, w u * Real.exp (-(1 / τ₁) * (t - u))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffVolterraForcing`. -/
lemma integroDiffVolterraForcing_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (g₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    integroDiffVolterraForcing τ₁ hτ₁ g₀ w t =
      g₀ * Real.exp (-(1 / τ₁) * t) + ∫ u in (0 : ℝ)..t, w u * Real.exp (-(1 / τ₁) * (t - u)) :=
  rfl

private lemma continuousOn_integroDiffVolterraForcing (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (g₀ : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) :
    ContinuousOn (integroDiffVolterraForcing τ₁ hτ₁ g₀ w) (Ici 0) := by
  intro t₀ ht₀
  have hsub : Icc (0 : ℝ) (t₀ + 1) ⊆ Ici 0 := Icc_subset_Ici_self
  have hIcc : ContinuousOn (integroDiffVolterraForcing τ₁ hτ₁ g₀ w) (Icc 0 (t₀ + 1)) := by
    have hb : (0 : ℝ) ≤ t₀ + 1 := by linarith [show (0 : ℝ) ≤ t₀ from ht₀]
    let proj := Set.projIcc (0 : ℝ) (t₀ + 1) hb
    let H : ℝ → ℝ → ℝ := fun t u ↦ w (proj u) * Real.exp (-(1 / τ₁) * (t - u))
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (proj p.2 : ℝ)) := by fun_prop
    have hw_proj : Continuous (fun p : ℝ × ℝ ↦ w (proj p.2)) :=
      (hw.mono hsub).comp_continuous hmap fun p ↦ (proj p.2).2
    have hH_exp : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-(1 / τ₁) * (p.1 - p.2))) := by fun_prop
    have hH : Continuous H.uncurry := hw_proj.mul hH_exp
    have hint_c : Continuous (fun t ↦ ∫ u in (0 : ℝ)..t, H t u) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_id
    have hinit_cont : Continuous (fun t : ℝ ↦ g₀ * Real.exp (-(1 / τ₁) * t)) := by fun_prop
    refine (hinit_cont.continuousOn.add hint_c.continuousOn).congr fun t ht ↦ ?_
    rw [integroDiffVolterraForcing_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_mem : u ∈ Icc (0 : ℝ) (t₀ + 1) := uIcc_subset_Icc ⟨le_rfl, hb⟩ ht hu
    have hpu : (proj u : ℝ) = u := by simp [proj, Set.projIcc_of_mem hb hu_mem]
    simp only [H, hpu]
  exact (hIcc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))

private lemma continuousOn_integroDiffVolterraKernel (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    {δ : ℝ → ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) :
    ContinuousOn (integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ).uncurry (Ici 0 ×ˢ Ici 0) := by
  intro p₀ hp₀
  let B : ℝ := max p₀.1 p₀.2 + 1
  have hB : 0 ≤ B := by
    have hp1 : 0 ≤ p₀.1 := hp₀.1
    linarith [le_max_left p₀.1 p₀.2]
  have hsub : Icc 0 B ⊆ Ici 0 := Icc_subset_Ici_self
  let proj := Set.projIcc (0 : ℝ) B hB
  let H : (ℝ × ℝ) → ℝ → ℝ :=
    fun p u ↦ δ (proj u) (proj p.2) * Real.exp (-(1 / τ₁) * (p.1 - u))
  have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ((proj q.2 : ℝ), (proj q.1.2 : ℝ))) := by
    fun_prop
  have hδ_proj : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ δ (proj q.2) (proj q.1.2)) :=
    (hδ.mono (Set.prod_mono hsub hsub)).comp_continuous hmap fun q ↦ ⟨(proj q.2).2, (proj q.1.2).2⟩
  have hH_exp : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ Real.exp (-(1 / τ₁) * (q.1.1 - q.2))) := by
    fun_prop
  have hH : Continuous H.uncurry := hδ_proj.mul hH_exp
  have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.1, H p u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.2, H p u :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hH continuous_snd
  have heq : (fun p : ℝ × ℝ ↦ ∫ u in p.2..p.1, H p u) =
      fun p : ℝ × ℝ ↦ (∫ u in (0 : ℝ)..p.1, H p u) - (∫ u in (0 : ℝ)..p.2, H p u) := by
    ext p
    have hi1 : IntervalIntegrable (H p) volume 0 p.2 :=
      (hH.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (H p) volume p.2 p.1 :=
      (hH.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
  have hIcc : ContinuousOn (integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ).uncurry
      (Icc 0 B ×ˢ Icc 0 B) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ -τ₅ * ∫ u in p.2..p.1, H p u :=
      continuous_const.mul (heq ▸ h1.sub h2)
    refine hcont.continuousOn.congr fun p hp ↦ ?_
    dsimp only [Function.uncurry]
    rw [integroDiffVolterraKernel_def]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_mem : u ∈ Icc 0 B := uIcc_subset_Icc hp.2 hp.1 hu
    have hpu : (proj u : ℝ) = u := by simp [proj, Set.projIcc_of_mem hB hu_mem]
    have hp2 : (proj p.2 : ℝ) = p.2 := by simp [proj, Set.projIcc_of_mem hB hp.2]
    simp only [H, hpu, hp2]
  have hmem_nhds : (Icc 0 B ×ˢ Icc 0 B) ∈ 𝓝[Ici 0 ×ˢ Ici 0] p₀ := by
    have h1n : Icc 0 B ∈ 𝓝[Ici 0] p₀.1 :=
      Icc_mem_nhdsWithin_Ici_of_lt (by linarith [le_max_left p₀.1 p₀.2])
    have h2n : Icc 0 B ∈ 𝓝[Ici 0] p₀.2 :=
      Icc_mem_nhdsWithin_Ici_of_lt (by linarith [le_max_right p₀.1 p₀.2])
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod h1n h2n
  have hp0_mem : p₀ ∈ Icc 0 B ×ˢ Icc 0 B :=
    ⟨⟨hp₀.1, by linarith [le_max_left p₀.1 p₀.2]⟩, ⟨hp₀.2, by linarith [le_max_right p₀.1 p₀.2]⟩⟩
  exact (hIcc p₀ hp0_mem).mono_of_mem_nhdsWithin hmem_nhds

private lemma intervalIntegral_triangular_fubini_zero {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Icc 0 t ×ˢ Icc 0 t)) :
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, f u s) =
      ∫ s in (0 : ℝ)..t, ∫ u in s..t, f u s := by
  classical
  let H : ℝ → ℝ → ℝ := fun s u ↦ if s ≤ u then f u s else 0
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc 0 t ×ˢ uIoc 0 t)) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hf_swap : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (Icc 0 t ×ˢ Icc 0 t) :=
      hf.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
    have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (uIoc 0 t ×ˢ uIoc 0 t) volume :=
      (hf_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le ht ▸ Ioc_subset_Icc_self)
          (uIoc_of_le ht ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ f p.2 p.1) := by
      ext ⟨s, u⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator hmeas_set
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hH_int : IntegrableOn H.uncurry (uIoc 0 t ×ˢ uIoc 0 t) volume := by
    have hfin : (volume : Measure (ℝ × ℝ)) (uIoc 0 t ×ˢ uIoc 0 t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨s, u⟩ hmem ↦ ?_
    rw [uIoc_of_le ht] at hmem
    dsimp [H, Function.uncurry]
    split_ifs
    · exact (hB (u, s) ⟨Ioc_subset_Icc_self hmem.2, Ioc_subset_Icc_self hmem.1⟩).trans
        (le_max_left _ _)
    · simp
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := t) (c := 0) (d := t)
    hH_int
  have hL : (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, H s u) =
      ∫ s in (0 : ℝ)..t, ∫ u in s..t, f u s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le ht] at hs
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hs.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hs.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {u : ℝ | ¬ u ≠ s} = 0 by simp)] with u hune hu
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : s ≤ u
    · simp [hle, lt_of_le_of_ne hle hune.symm, hu.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, H s u) =
      ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, f u s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [uIoc_of_le ht] at hu
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hu.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hu.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s hs ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : s ≤ u <;> simp [hle, hs.1]
  rw [← hL, ← hR, hswap]

private lemma integroDiff_fubini_eq {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) {δ : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) (hg : ContinuousOn g (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, (τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) * Real.exp (-(1 / τ₁) * (t - u))) =
      -(∫ s in (0 : ℝ)..t, integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ t s * g s) := by
  have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  let f : ℝ → ℝ → ℝ := fun u s ↦ τ₅ * (δ u s * g s) * Real.exp (-(1 / τ₁) * (t - u))
  have hf_cont : ContinuousOn f.uncurry (Icc 0 t ×ˢ Icc 0 t) :=
    ((continuousOn_const.mul ((hδ.mono (Set.prod_mono hsub hsub)).mul
      (hg.comp continuousOn_snd fun _ hp ↦ hsub hp.2))).mul
      (Continuous.continuousOn (by fun_prop)))
  have hswap := intervalIntegral_triangular_fubini_zero ht hf_cont
  have hL : (∫ u in (0 : ℝ)..t, (τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
      Real.exp (-(1 / τ₁) * (t - u))) =
      ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, f u s := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  have hR : (∫ s in (0 : ℝ)..t, ∫ u in s..t, f u s) =
      -(∫ s in (0 : ℝ)..t, integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ t s * g s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [integroDiffVolterraKernel_def, neg_mul, neg_mul, neg_neg, mul_comm _ (g s),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [f]
    ring
  rw [hL, hswap, hR]

private lemma integroDiff_integral_split_add {τ₁ τ₅ : ℝ} {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0)) (hw : ContinuousOn w (Ici 0))
    (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, (w u + τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
        Real.exp (-(1 / τ₁) * (t - u))) =
      (∫ u in (0 : ℝ)..t, w u * Real.exp (-(1 / τ₁) * (t - u))) +
      (∫ u in (0 : ℝ)..t, (τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) *
        Real.exp (-(1 / τ₁) * (t - u))) := by
  have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hw_int : IntervalIntegrable (fun u ↦ w u * Real.exp (-(1 / τ₁) * (t - u))) volume 0 t :=
    ((hw.mul (Continuous.continuousOn (by fun_prop))).mono hsub).intervalIntegrable
  have hd_int : IntervalIntegrable
      (fun u ↦ (τ₅ * ∫ s in (0 : ℝ)..u, δ u s * g s) * Real.exp (-(1 / τ₁) * (t - u)))
      volume 0 t :=
    (((continuousOn_const.mul (continuousOn_integroDiff_integral hδ hg)).mul
      (Continuous.continuousOn (by fun_prop))).mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_add hw_int hd_int]
  exact intervalIntegral.integral_congr fun u _ ↦ add_mul _ _ _

/-- **Equivalence between the integro-differential equation and a scalar second-kind Volterra
integral equation**: for $\tau_1 \neq 0$, jointly continuous $\delta$, and continuous $w$, a
function $g$ solves the integro-differential Banister equation with $g(0) = g_0$ iff $g$ satisfies
$$g(t) + \int_0^t K(t, s) g(s)\,\mathrm{d}s = F(t) \qquad (t \ge 0)$$
in the sense of `PaperLib.MeasureTheory.IsScalarVolterraSolOn`. -/
theorem isIntegroDiffBanisterSol_iff_isScalarVolterraSolOn {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (τ₅ g₀ : ℝ)
    {δ : ℝ → ℝ → ℝ} {w g : ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0))
    (hw : ContinuousOn w (Ici 0)) :
    (IsIntegroDiffBanisterSol τ₁ τ₅ δ w g ∧ g 0 = g₀) ↔
      IsScalarVolterraSolOn (integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ) 0 (Ici 0)
        (integroDiffVolterraForcing τ₁ hτ₁ g₀ w) g := by
  constructor
  · rintro ⟨hsol, hg0⟩
    refine ⟨hsol.continuousOn, fun t ht ↦ ?_⟩
    have hglob :=
      (isIntegroDiffBanisterSol_iff_global_integral hτ₁ hδ hw hsol.continuousOn).mp hsol t ht
    rw [hglob, hg0, integroDiff_integral_split_add hδ hw hsol.continuousOn ht,
      integroDiff_fubini_eq hτ₁ τ₅ hδ hsol.continuousOn ht, integroDiffVolterraForcing_def]
    ring
  · intro hv
    have hg0 : g 0 = g₀ := by
      have h0 := hv.eq_at_left le_rfl
      simpa [integroDiffVolterraForcing_def] using h0
    refine ⟨(isIntegroDiffBanisterSol_iff_global_integral hτ₁ hδ hw hv.continuousOn).mpr
      fun t ht ↦ ?_, hg0⟩
    have hvt := hv.2 t ht
    rw [integroDiffVolterraForcing_def] at hvt
    rw [hg0, integroDiff_integral_split_add hδ hw hv.continuousOn ht,
      integroDiff_fubini_eq hτ₁ τ₅ hδ hv.continuousOn ht]
    linarith [hvt]

/-- **Global existence and uniqueness for the integro-differential Banister equation**: for
$\tau_1 \neq 0$, any jointly continuous kernel $\delta$ on $[0, \infty)^2$, continuous training load
$w$ on $[0, \infty)$, and initial value $g_0 \in \mathbb{R}$, there exists a unique continuous
solution $g$ on $[0, \infty)$ satisfying the integro-differential equation with $g(0) = g_0$.
Proved by patching compact-interval Volterra solutions from
`PaperLib.MeasureTheory.exists_isScalarVolterraSolOn_Icc` and using
`PaperLib.MeasureTheory.IsScalarVolterraSolOn.eqOn_Ici`. -/
theorem existsUnique_isIntegroDiffBanisterSol {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) (τ₅ g₀ : ℝ)
    {δ : ℝ → ℝ → ℝ} {w : ℝ → ℝ} (hδ : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0))
    (hw : ContinuousOn w (Ici 0)) :
    ∃ g : ℝ → ℝ, IsIntegroDiffBanisterSol τ₁ τ₅ δ w g ∧ g 0 = g₀ ∧
      ∀ h : ℝ → ℝ, IsIntegroDiffBanisterSol τ₁ τ₅ δ w h → h 0 = g₀ → EqOn h g (Ici 0) := by
  let K := integroDiffVolterraKernel τ₁ hτ₁ τ₅ δ
  let F := integroDiffVolterraForcing τ₁ hτ₁ g₀ w
  have hK : ContinuousOn K.uncurry (Ici 0 ×ˢ Ici 0) :=
    continuousOn_integroDiffVolterraKernel τ₁ hτ₁ τ₅ hδ
  have hF : ContinuousOn F (Ici 0) := continuousOn_integroDiffVolterraForcing τ₁ hτ₁ g₀ hw
  have hloc : ∀ N : ℕ, ∃ u : ℝ → ℝ, IsScalarVolterraSolOn K 0 (Icc 0 (N : ℝ)) F u ∧
      ∀ v : ℝ → ℝ, IsScalarVolterraSolOn K 0 (Icc 0 (N : ℝ)) F v → EqOn v u (Icc 0 (N : ℝ)) := by
    intro N
    have hsub : Icc (0 : ℝ) (N : ℝ) ⊆ Ici 0 := Icc_subset_Ici_self
    exact exists_isScalarVolterraSolOn_Icc (Nat.cast_nonneg N)
      (hK.mono (Set.prod_mono hsub hsub)) (hF.mono hsub)
  let uN : ℕ → ℝ → ℝ := fun N ↦ Classical.choose (hloc N)
  have huN_sol : ∀ N : ℕ, IsScalarVolterraSolOn K 0 (Icc 0 (N : ℝ)) F (uN N) :=
    fun N ↦ (Classical.choose_spec (hloc N)).1
  have huN_uniq : ∀ N : ℕ, ∀ v : ℝ → ℝ,
      IsScalarVolterraSolOn K 0 (Icc 0 (N : ℝ)) F v → EqOn v (uN N) (Icc 0 (N : ℝ)) :=
    fun N ↦ (Classical.choose_spec (hloc N)).2
  have hcompat : ∀ M N : ℕ, M ≤ N → EqOn (uN N) (uN M) (Icc 0 (M : ℝ)) := by
    intro M N hMN
    have hsub : Icc (0 : ℝ) (M : ℝ) ⊆ Icc (0 : ℝ) (N : ℝ) :=
      Icc_subset_Icc_right (Nat.cast_le.mpr hMN)
    exact huN_uniq M (uN N) ((huN_sol N).mono hsub)
  let g : ℝ → ℝ := fun t ↦ uN (Nat.floor t + 1) t
  have hg_agree : ∀ N : ℕ, EqOn g (uN N) (Icc 0 (N : ℝ)) := by
    intro N t ht
    have hlt_floor : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hlt_cast : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ) := by push_cast; exact hlt_floor.le
    rcases le_or_gt (Nat.floor t + 1) N with hkm | hmk
    · exact (hcompat (Nat.floor t + 1) N hkm ⟨ht.1, hlt_cast⟩).symm
    · exact hcompat N (Nat.floor t + 1) hmk.le ht
  have hg_cont : ContinuousOn g (Ici 0) := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have hc := (huN_sol N).continuousOn.congr fun s hs ↦ hg_agree N hs
    exact (hc t ⟨ht, hN.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hN)
  have hg_volt : IsScalarVolterraSolOn K 0 (Ici 0) F g := by
    refine ⟨hg_cont, fun t ht ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hsolN := (huN_sol N).2 t ⟨ht, hN⟩
    have hcongr : (∫ s in (0 : ℝ)..t, K t s * g s) = ∫ s in (0 : ℝ)..t, K t s * uN N s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [hg_agree N ⟨hs.1, hs.2.trans hN⟩]
    rw [hg_agree N ⟨ht, hN⟩, hcongr, hsolN]
  obtain ⟨hg_sol, hg0⟩ :=
    (isIntegroDiffBanisterSol_iff_isScalarVolterraSolOn hτ₁ τ₅ g₀ hδ hw).mpr hg_volt
  refine ⟨g, hg_sol, hg0, fun h hh_sol hh0 ↦ ?_⟩
  have hv := (isIntegroDiffBanisterSol_iff_isScalarVolterraSolOn hτ₁ τ₅ g₀ hδ hw).mp ⟨hh_sol, hh0⟩
  exact hv.eqOn_Ici hK hg_volt

end VolterraWellPosedness

section IntegroDiffDiscrete

/-- One step of the semi-discrete integral approximation (for $\tau_1 \neq 0$):
$$g(k) e^{-\frac{1}{\tau_1}} + \left[w(k) + \tau_5 \int_0^k \delta(k, s) g(s)\,\mathrm{d}s\right]
e^{-\frac{1}{\tau_1}}.$$ -/
noncomputable def integroDiffIntegralStep (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    (δ : ℝ → ℝ → ℝ) (w g : ℝ → ℝ) (k : ℕ) : ℝ :=
  g k * Real.exp (-(1 / τ₁)) +
    (w k + τ₅ * ∫ s in (0 : ℝ)..(k : ℝ), δ k s * g s) * Real.exp (-(1 / τ₁))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffIntegralStep`. -/
lemma integroDiffIntegralStep_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℝ → ℝ → ℝ)
    (w g : ℝ → ℝ) (k : ℕ) :
    integroDiffIntegralStep τ₁ hτ₁ τ₅ δ w g k =
      g k * Real.exp (-(1 / τ₁)) +
        (w k + τ₅ * ∫ s in (0 : ℝ)..(k : ℝ), δ k s * g s) * Real.exp (-(1 / τ₁)) := rfl

/-- One step of the discrete finite-sum approximation (for $\tau_1 \neq 0$):
$$\left[w(k) + g(k) + \tau_5 \sum_{j = k - 3}^{k - 1} \delta(k, j) g(j)\right]
e^{-\frac{1}{\tau_1}}.$$ -/
noncomputable def integroDiffDiscreteStep (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℤ → ℤ → ℝ)
    (w g : ℤ → ℝ) (k : ℤ) : ℝ :=
  (w k + g k + τ₅ * ∑ j ∈ Finset.Ico (k - 3) k, δ k j * g j) * Real.exp (-(1 / τ₁))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffDiscreteStep`. -/
lemma integroDiffDiscreteStep_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℤ → ℤ → ℝ)
    (w g : ℤ → ℝ) (k : ℤ) :
    integroDiffDiscreteStep τ₁ hτ₁ τ₅ δ w g k =
      (w k + g k + τ₅ * ∑ j ∈ Finset.Ico (k - 3) k, δ k j * g j) * Real.exp (-(1 / τ₁)) := rfl

/-- Discrete global double-sum formula (for $\tau_1 \neq 0$):
$$g(n) = \sum_{i = 0}^{n - 1} \left[w(i) + \tau_5 \sum_{j = 0}^{i - 1} \delta(i, j) g(j)\right]
e^{-\frac{1}{\tau_1}(n - i)}.$$ -/
noncomputable def integroDiffDiscreteSum (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℤ → ℤ → ℝ)
    (w g : ℤ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (0 : ℤ) n,
    (w i + τ₅ * ∑ j ∈ Finset.Ico (0 : ℤ) i, δ i j * g j) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffDiscreteSum`. -/
lemma integroDiffDiscreteSum_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℤ → ℤ → ℝ)
    (w g : ℤ → ℝ) (n : ℕ) :
    integroDiffDiscreteSum τ₁ hτ₁ τ₅ δ w g n =
      ∑ i ∈ Finset.Ico (0 : ℤ) n,
        (w i + τ₅ * ∑ j ∈ Finset.Ico (0 : ℤ) i, δ i j * g j) *
          Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := rfl

/-- Weighted kernel double sum with row start $a \in \mathbb{Z}$ and dynamic column lower bound
$l(i) \in \mathbb{Z}$ (for $\tau_1 \neq 0$):
$$\sum_{i = a}^{n - 1} \sum_{j = l(i)}^{i - 1} \delta(i, j) g(j) e^{-\frac{1}{\tau_1}(n - i)}.$$ -/
noncomputable def integroDiffDiscreteDoubleSum (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (δ : ℤ → ℤ → ℝ)
    (g : ℤ → ℝ) (a : ℤ) (l : ℤ → ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico a n,
    ∑ j ∈ Finset.Ico (l i) i, δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffDiscreteDoubleSum`. -/
lemma integroDiffDiscreteDoubleSum_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (δ : ℤ → ℤ → ℝ)
    (g : ℤ → ℝ) (a : ℤ) (l : ℤ → ℤ) (n : ℕ) :
    integroDiffDiscreteDoubleSum τ₁ hτ₁ δ g a l n =
      ∑ i ∈ Finset.Ico a n,
        ∑ j ∈ Finset.Ico (l i) i, δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := rfl

/-- **Splitting the discrete double sum**: for $\tau_1 \neq 0$, when $w(0) = 0$ and $g(0) = 0$, the
$i = 0$ and $j = 0$ boundary terms vanish so `Papers.arxiv_1612_08591.integroDiffDiscreteSum` equals
$$\sum_{i = 1}^{n - 1} w(i) e^{-\frac{1}{\tau_1}(n - i)} +
\tau_5 \sum_{i = 0}^{n - 1} \sum_{j = 1}^{i - 1} \delta(i, j) g(j)
e^{-\frac{1}{\tau_1}(n - i)}.$$ -/
theorem integroDiffDiscrete_sum_eq_line324 (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (δ : ℤ → ℤ → ℝ)
    {w g : ℤ → ℝ} (hw0 : w 0 = 0) (hg0 : g 0 = 0) (n : ℕ) :
    integroDiffDiscreteSum τ₁ hτ₁ τ₅ δ w g n =
      ∑ i ∈ Finset.Ico (1 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) +
        τ₅ * integroDiffDiscreteDoubleSum τ₁ hτ₁ δ g 0 (fun _ ↦ 1) n := by
  rw [integroDiffDiscreteSum_def, integroDiffDiscreteDoubleSum_def]
  have hexp : ∑ i ∈ Finset.Ico (0 : ℤ) n,
      (w i + τ₅ * ∑ j ∈ Finset.Ico (0 : ℤ) i, δ i j * g j) *
        Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ i ∈ Finset.Ico (0 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) +
        τ₅ * ∑ i ∈ Finset.Ico (0 : ℤ) n,
          (∑ j ∈ Finset.Ico (0 : ℤ) i, δ i j * g j) *
            Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hw_trim : ∑ i ∈ Finset.Ico (0 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ i ∈ Finset.Ico (1 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
    cases n with
    | zero => simp
    | succ n =>
      have hn1 : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
      have h01 : Finset.Ico (0 : ℤ) 1 = {0} := by ext k; simp; omega
      rw [sum_Ico_split_int (zero_le_one : (0 : ℤ) ≤ 1) hn1, h01]
      simp [hw0]
  have hd_trim : ∀ i ∈ Finset.Ico (0 : ℤ) n,
      (∑ j ∈ Finset.Ico (0 : ℤ) i, δ i j * g j) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
        ∑ j ∈ Finset.Ico (1 : ℤ) i, δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
    intro i hi
    rw [Finset.sum_mul]
    rcases le_or_gt i 0 with hi0 | hi0
    · have ha : Finset.Ico (0 : ℤ) i = ∅ := Finset.Ico_eq_empty_of_le hi0
      have hb : Finset.Ico (1 : ℤ) i = ∅ := Finset.Ico_eq_empty_of_le (hi0.trans zero_le_one)
      simp [ha, hb]
    · have hi1 : (1 : ℤ) ≤ i := by omega
      have h01 : Finset.Ico (0 : ℤ) 1 = {0} := by ext k; simp; omega
      rw [sum_Ico_split_int (zero_le_one : (0 : ℤ) ≤ 1) hi1, h01]
      simp [hg0]
  rw [hexp, hw_trim, Finset.sum_congr rfl hd_trim]

/-- Three-tap support hypothesis on the discrete kernel $\delta$:
$\delta(i, j) = 0$ whenever $j \notin \{i - 3, i - 2, i - 1\}$. -/
def HasThreeTapLag (δ : ℤ → ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, (δ i j ≠ 0 → j = i - 3 ∨ j = i - 2 ∨ j = i - 1)

/-- Definitional unfolding of `Papers.arxiv_1612_08591.HasThreeTapLag`. -/
lemma hasThreeTapLag_def (δ : ℤ → ℤ → ℝ) :
    HasThreeTapLag δ = ∀ i j : ℤ, (δ i j ≠ 0 → j = i - 3 ∨ j = i - 2 ∨ j = i - 1) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.HasThreeTapLag`. -/
@[simp, grind =]
lemma hasThreeTapLag_iff (δ : ℤ → ℤ → ℝ) :
    HasThreeTapLag δ ↔ ∀ i j : ℤ, (δ i j ≠ 0 → j = i - 3 ∨ j = i - 2 ∨ j = i - 1) := Iff.rfl

private lemma threeTap_inner_eq (δ : ℤ → ℤ → ℝ) (hδ : HasThreeTapLag δ) (f : ℤ → ℝ) (i : ℤ) :
    ∑ j ∈ Finset.Ico (1 : ℤ) i, δ i j * f j =
      ∑ j ∈ Finset.Ico (max 1 (i - 3)) i, δ i j * f j := by
  have hsub : Finset.Ico (max 1 (i - 3)) i ⊆ Finset.Ico (1 : ℤ) i := by
    intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    exact ⟨(le_max_left _ _).trans hj.1, hj.2⟩
  refine (Finset.sum_subset hsub fun j hj hj_not ↦ ?_).symm
  simp only [Finset.mem_Ico, not_and, not_lt] at hj hj_not
  have hlt : j < i - 3 := by
    have hlt_max : j < max 1 (i - 3) := by
      by_contra hge
      exact absurd (hj_not (not_lt.mp hge)) (not_le.mpr hj.2)
    omega
  have hzero : δ i j = 0 := by
    by_contra hne
    rcases hδ i j hne with h1 | h2 | h3 <;> omega
  simp [hzero]

/-- **Compact-lag summation truncation**: for $\tau_1 \neq 0$, under
`Papers.arxiv_1612_08591.HasThreeTapLag δ`, for every $n \in \mathbb{N}$ the double sum truncates
at each row to the three previous indices
$j \in \{\max(1, i - 3), \ldots, i - 1\}$:
$$\sum_{i = 0}^{n - 1} \sum_{j = 1}^{i - 1} \delta(i, j) g(j) e^{-\frac{1}{\tau_1}(n - i)}
  = \sum_{i = 2}^{n - 1} \sum_{j = \max(1, i - 3)}^{i - 1} \delta(i, j) g(j)
    e^{-\frac{1}{\tau_1}(n - i)}.$$ -/
theorem integroDiffDiscrete_sum_eq_line340 (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) {δ : ℤ → ℤ → ℝ}
    (hδ : HasThreeTapLag δ) (g : ℤ → ℝ) (n : ℕ) :
    integroDiffDiscreteDoubleSum τ₁ hτ₁ δ g 0 (fun _ ↦ 1) n =
      integroDiffDiscreteDoubleSum τ₁ hτ₁ δ g 2 (fun i ↦ max 1 (i - 3)) n := by
  rw [integroDiffDiscreteDoubleSum_def, integroDiffDiscreteDoubleSum_def]
  have hrow : ∀ i : ℤ, ∑ j ∈ Finset.Ico (1 : ℤ) i,
        δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ j ∈ Finset.Ico (max 1 (i - 3)) i,
        δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
    intro i
    simp_rw [← Finset.sum_mul]
    rw [threeTap_inner_eq δ hδ g i]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
  rcases le_or_gt (n : ℤ) 2 with hn | hn
  · have h2e : Finset.Ico (2 : ℤ) n = ∅ := Finset.Ico_eq_empty_of_le hn
    rw [h2e, Finset.sum_empty]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    have hie : Finset.Ico (max 1 (i - 3)) i = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [hie]
  · have h02 : Finset.Ico (0 : ℤ) 2 = {0, 1} := by ext k; simp; omega
    rw [sum_Ico_split_int (by norm_num : (0 : ℤ) ≤ 2) hn.le, h02,
      Finset.sum_pair (by omega : (0 : ℤ) ≠ 1)]
    simp

/-- **Compact-lag summation swap**: for $\tau_1 \neq 0$, assuming
`Papers.arxiv_1612_08591.HasThreeTapLag δ` and $n \ge 4$, reordering
`Papers.arxiv_1612_08591.integroDiffDiscreteDoubleSum` by $j$ yields
$$\sum_{i = 0}^{n - 1} \sum_{j = 1}^{i - 1} \delta(i, j) g(j) e^{-\frac{1}{\tau_1}(n - i)} =
  \sum_{j = 1}^{n - 4} \left[\sum_{i = j + 1}^{j + 3} \delta(i, j)
    e^{-\frac{1}{\tau_1}(n - i)}\right] g(j) +
  \left[\sum_{i = n - 2}^{n - 1} \delta(i, n - 3) e^{-\frac{1}{\tau_1}(n - i)}\right] g(n - 3) +
  \delta(n - 1, n - 2) e^{-\frac{1}{\tau_1}} g(n - 2).$$ -/
theorem integroDiffDiscrete_sum_eq_line357 (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) {δ : ℤ → ℤ → ℝ}
    (hδ : HasThreeTapLag δ) (g : ℤ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    integroDiffDiscreteDoubleSum τ₁ hτ₁ δ g 0 (fun _ ↦ 1) n =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 3),
        (∑ i ∈ Finset.Ico (j + 1) (j + 4), δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g j +
      (∑ i ∈ Finset.Ico ((n : ℤ) - 2) n,
        δ i ((n : ℤ) - 3) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g ((n : ℤ) - 3) +
      δ ((n : ℤ) - 1) ((n : ℤ) - 2) * Real.exp (-(1 / τ₁)) * g ((n : ℤ) - 2) := by
  rw [integroDiffDiscreteDoubleSum_def]
  let F : ℤ → ℤ → ℝ := fun i j ↦ δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) * g j
  have hswap : ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (1 : ℤ) i, F i j =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
        ∑ i ∈ Finset.Ico (j + 1) (n : ℤ), F i j := by
    have hs1 : ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (1 : ℤ) i, F i j =
        ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
          if j < i then F i j else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Ico] at *; omega)
        fun _ _ ↦ rfl
    have hs2 : ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1), ∑ i ∈ Finset.Ico (j + 1) (n : ℤ), F i j =
        ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1), ∑ i ∈ Finset.Ico (0 : ℤ) n,
          if j < i then F i j else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_Ico] at *; omega)
        fun _ _ ↦ rfl
    rw [hs1, hs2, Finset.sum_comm]
  have hcol_trim : ∀ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
      ∑ i ∈ Finset.Ico (j + 1) (n : ℤ), F i j =
        ∑ i ∈ Finset.Ico (j + 1) (min (j + 4) (n : ℤ)), F i j := by
    intro j _
    have hsub : Finset.Ico (j + 1) (min (j + 4) (n : ℤ)) ⊆ Finset.Ico (j + 1) (n : ℤ) := by
      intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      exact ⟨hi.1, lt_of_lt_of_le hi.2 (min_le_right _ _)⟩
    refine (Finset.sum_subset hsub fun i hi hi_not ↦ ?_).symm
    simp only [Finset.mem_Ico, not_and, not_lt] at hi hi_not
    have hi_ge : j + 4 ≤ i := by
      have hge_min : min (j + 4) (n : ℤ) ≤ i := hi_not hi.1
      omega
    have hzero : δ i j = 0 := by
      by_contra hne
      rcases hδ i j hne with h1 | h2 | h3 <;> omega
    simp [F, hzero]
  have hcol_rew : ∀ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
      ∑ i ∈ Finset.Ico (j + 1) (min (j + 4) (n : ℤ)), F i j =
        (∑ i ∈ Finset.Ico (j + 1) (min (j + 4) (n : ℤ)),
          δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g j := by
    intro j _
    rw [Finset.sum_mul]
  have hsum_F : ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (1 : ℤ) i,
        δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
        (∑ i ∈ Finset.Ico (j + 1) (min (j + 4) (n : ℤ)),
          δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g j := by
    calc ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (1 : ℤ) i,
          δ i j * g j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))
        = ∑ i ∈ Finset.Ico (0 : ℤ) n, ∑ j ∈ Finset.Ico (1 : ℤ) i, F i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [F]; ring
      _ = ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1), ∑ i ∈ Finset.Ico (j + 1) (n : ℤ), F i j := hswap
      _ = ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
            (∑ i ∈ Finset.Ico (j + 1) (min (j + 4) (n : ℤ)),
              δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hcol_trim j hj, hcol_rew j hj]
  rw [hsum_F]
  have hn1 : (1 : ℤ) ≤ (n : ℤ) - 3 := by omega
  have hn2 : (n : ℤ) - 3 ≤ (n : ℤ) - 1 := by omega
  have htail : Finset.Ico ((n : ℤ) - 3) ((n : ℤ) - 1) = {(n : ℤ) - 3, (n : ℤ) - 2} := by
    ext j; simp; omega
  have hne : (n : ℤ) - 3 ≠ (n : ℤ) - 2 := by omega
  rw [sum_Ico_split_int hn1 hn2, htail, Finset.sum_pair hne]
  have hmain : ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 3),
        (∑ i ∈ Finset.Ico (j + 1) (min (j + 4) (n : ℤ)),
          δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g j =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 3),
        (∑ i ∈ Finset.Ico (j + 1) (j + 4), δ i j * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) * g j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    rw [min_eq_left (by omega : j + 4 ≤ (n : ℤ))]
  have hmin3 : min ((n : ℤ) - 3 + 4) (n : ℤ) = (n : ℤ) := by omega
  have hmin2 : min ((n : ℤ) - 2 + 4) (n : ℤ) = (n : ℤ) := by omega
  have heq3 : (n : ℤ) - 3 + 1 = (n : ℤ) - 2 := by omega
  have heq2 : (n : ℤ) - 2 + 1 = (n : ℤ) - 1 := by omega
  have hsingle : Finset.Ico ((n : ℤ) - 1) (n : ℤ) = {(n : ℤ) - 1} := by ext k; simp; omega
  have hexp_one : -(1 / τ₁) * ((n : ℝ) - (((n : ℤ) - 1 : ℤ) : ℝ)) = -(1 / τ₁) := by
    push_cast; ring
  rw [hmain, hmin3, hmin2, heq3, heq2, hsingle, Finset.sum_singleton, hexp_one, ← add_assoc]

/-- One step of the fixed-weight discrete recurrence (for $\tau_1 \neq 0$) with weights $0.5, 0.3,
0.2$ at lags $1, 2, 3$:
$$\left[w(k) + g(k) + 0.5 \tau_5 g(k - 1) + 0.3 \tau_5 g(k - 2) + 0.2 \tau_5 g(k - 3)\right]
e^{-\frac{1}{\tau_1}}.$$ -/
noncomputable def integroDiffFixedWeightsStep (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    (w g : ℤ → ℝ) (k : ℤ) : ℝ :=
  (w k + g k + (0.5 : ℝ) * τ₅ * g (k - 1) + (0.3 : ℝ) * τ₅ * g (k - 2) +
    (0.2 : ℝ) * τ₅ * g (k - 3)) * Real.exp (-(1 / τ₁))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffFixedWeightsStep`. -/
lemma integroDiffFixedWeightsStep_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (w g : ℤ → ℝ)
    (k : ℤ) :
    integroDiffFixedWeightsStep τ₁ hτ₁ τ₅ w g k =
      (w k + g k + (0.5 : ℝ) * τ₅ * g (k - 1) + (0.3 : ℝ) * τ₅ * g (k - 2) +
        (0.2 : ℝ) * τ₅ * g (k - 3)) * Real.exp (-(1 / τ₁)) := rfl

/-- Fixed-weight discrete kernel taking $\delta(i, i - 1) = 0.5$, $\delta(i, i - 2) = 0.3$,
$\delta(i, i - 3) = 0.2$, and $0$ elsewhere. -/
noncomputable def integroDiffFixedKernel (i j : ℤ) : ℝ :=
  if j = i - 1 then 0.5 else if j = i - 2 then 0.3 else if j = i - 3 then 0.2 else 0

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffFixedKernel`. -/
lemma integroDiffFixedKernel_def (i j : ℤ) :
    integroDiffFixedKernel i j =
      if j = i - 1 then 0.5 else if j = i - 2 then 0.3 else if j = i - 3 then 0.2 else 0 :=
  rfl

/-- `Papers.arxiv_1612_08591.integroDiffFixedKernel` is supported on the three immediately
preceding lags $\{i - 3, i - 2, i - 1\}$. -/
lemma hasThreeTapLag_integroDiffFixedKernel : HasThreeTapLag integroDiffFixedKernel := by
  intro i j hne
  dsimp only [integroDiffFixedKernel] at hne
  split_ifs at hne with h1 h2 h3
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inl h3
  · exact False.elim (hne rfl)

/-- For `Papers.arxiv_1612_08591.integroDiffFixedKernel` and $\tau_1 \neq 0$, the general sum step
`Papers.arxiv_1612_08591.integroDiffDiscreteStep` equals
`Papers.arxiv_1612_08591.integroDiffFixedWeightsStep`. -/
theorem integroDiffDiscreteStep_fixedKernel_eq (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (w g : ℤ → ℝ)
    (k : ℤ) :
    integroDiffDiscreteStep τ₁ hτ₁ τ₅ integroDiffFixedKernel w g k =
      integroDiffFixedWeightsStep τ₁ hτ₁ τ₅ w g k := by
  have hIco : Finset.Ico (k - 3) k = {k - 3, k - 2, k - 1} := by ext j; simp; omega
  have hk32 : k - 3 ∉ ({k - 2, k - 1} : Finset ℤ) := by simp
  have hk21 : k - 2 ∉ ({k - 1} : Finset ℤ) := by simp
  rw [integroDiffDiscreteStep_def, integroDiffFixedWeightsStep_def, hIco,
    Finset.sum_insert hk32, Finset.sum_insert hk21, Finset.sum_singleton]
  have hf1 : integroDiffFixedKernel k (k - 1) = 0.5 := by simp [integroDiffFixedKernel]
  have hf2 : integroDiffFixedKernel k (k - 2) = 0.3 := by
    simp only [integroDiffFixedKernel, show ¬ (k - 2 = k - 1) by omega, ↓reduceIte]
  have hf3 : integroDiffFixedKernel k (k - 3) = 0.2 := by
    simp only [integroDiffFixedKernel, show ¬ (k - 3 = k - 1) by omega,
      show ¬ (k - 3 = k - 2) by omega, ↓reduceIte]
  rw [hf1, hf2, hf3]
  ring

/-- Explicit sequence `ℤ → ℝ` generated by the fixed-weight discrete recurrence (for
$\tau_1 \neq 0$) from initial history `gInit` on `ℤ_{\le 0}`. -/
noncomputable def integroDiffFixedWeightsSeq (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    (w gInit : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then
    (Nat.rec (motive := fun _ ↦ ℝ × ℝ × ℝ × ℝ) (gInit (-3), gInit (-2), gInit (-1), gInit 0)
      (fun m q ↦ (q.2.1, q.2.2.1, q.2.2.2,
        (w m + q.2.2.2 + (0.5 : ℝ) * τ₅ * q.2.2.1 + (0.3 : ℝ) * τ₅ * q.2.1 +
          (0.2 : ℝ) * τ₅ * q.1) * Real.exp (-(1 / τ₁)))) k.toNat).2.2.2
  else gInit k

/-- Definitional unfolding of `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq`. -/
lemma integroDiffFixedWeightsSeq_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ) (w gInit : ℤ → ℝ)
    (k : ℤ) :
    integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit k =
      if 0 ≤ k then
        (Nat.rec (motive := fun _ ↦ ℝ × ℝ × ℝ × ℝ) (gInit (-3), gInit (-2), gInit (-1), gInit 0)
          (fun m q ↦ (q.2.1, q.2.2.1, q.2.2.2,
            (w m + q.2.2.2 + (0.5 : ℝ) * τ₅ * q.2.2.1 + (0.3 : ℝ) * τ₅ * q.2.1 +
              (0.2 : ℝ) * τ₅ * q.1) * Real.exp (-(1 / τ₁)))) k.toNat).2.2.2
      else gInit k := rfl

@[simp, grind =]
lemma integroDiffFixedWeightsSeq_of_nonpos (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    (w gInit : ℤ → ℝ) {k : ℤ} (hk : k ≤ 0) :
    integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit k = gInit k := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp [integroDiffFixedWeightsSeq]
  · simp [integroDiffFixedWeightsSeq, not_le.mpr hlt]

/-- **Step-level bridge between the fixed-weight integral recurrence and the three-delay discrete
recurrence**: for $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$, when $-\frac{1}{\tau_2} = 0.5 \tau_5$,
$-\frac{1}{\tau_3} = 0.3 \tau_5$, and $-\frac{1}{\tau_4} = 0.2 \tau_5$ (which automatically forces
$\tau_5 \neq 0$), `Papers.arxiv_1612_08591.integroDiffFixedWeightsStep` coincides identically with
`Papers.arxiv_1612_08591.threeDelayDiscreteStep`. -/
theorem integroDiffFixedWeightsStep_eq_threeDelayDiscreteStep {τ₁ τ₂ τ₃ τ₄ τ₅ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂_ne : τ₂ ≠ 0) (hτ₃_ne : τ₃ ≠ 0) (hτ₄_ne : τ₄ ≠ 0)
    (hτ₂ : -(1 / τ₂) = (0.5 : ℝ) * τ₅) (hτ₃ : -(1 / τ₃) = (0.3 : ℝ) * τ₅)
    (hτ₄ : -(1 / τ₄) = (0.2 : ℝ) * τ₅) (w g : ℤ → ℝ) (k : ℤ) :
    integroDiffFixedWeightsStep τ₁ hτ₁ τ₅ w g k =
      threeDelayDiscreteStep τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂_ne hτ₃_ne hτ₄_ne w g k := by
  rw [integroDiffFixedWeightsStep_def, threeDelayDiscreteStep_def, ← hτ₂, ← hτ₃, ← hτ₄]
  ring

/-- **Sequence-level coincidence between the fixed-weight integral recurrence and the three-delay
discrete recurrence**: for $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$, the full trajectories
generated by `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq` and
`Papers.arxiv_1612_08591.threeDelayDiscrete` agree at every integer
$k \in \mathbb{Z}$ under $-\frac{1}{\tau_2} = 0.5 \tau_5$, $-\frac{1}{\tau_3} = 0.3 \tau_5$, and
$-\frac{1}{\tau_4} = 0.2 \tau_5$ (which automatically forces $\tau_5 \neq 0$). -/
theorem integroDiffFixedWeightsSeq_eq_threeDelayDiscrete {τ₁ τ₂ τ₃ τ₄ τ₅ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂_ne : τ₂ ≠ 0) (hτ₃_ne : τ₃ ≠ 0) (hτ₄_ne : τ₄ ≠ 0)
    (hτ₂ : -(1 / τ₂) = (0.5 : ℝ) * τ₅) (hτ₃ : -(1 / τ₃) = (0.3 : ℝ) * τ₅)
    (hτ₄ : -(1 / τ₄) = (0.2 : ℝ) * τ₅) (w gInit : ℤ → ℝ) (k : ℤ) :
    integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit k =
      threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂_ne hτ₃_ne hτ₄_ne w gInit k := by
  rw [integroDiffFixedWeightsSeq, threeDelayDiscrete_def]
  have hfun : (fun (m : ℕ) (q : ℝ × ℝ × ℝ × ℝ) ↦ (q.2.1, q.2.2.1, q.2.2.2,
        (w m + q.2.2.2 + (0.5 : ℝ) * τ₅ * q.2.2.1 + (0.3 : ℝ) * τ₅ * q.2.1 +
          (0.2 : ℝ) * τ₅ * q.1) * Real.exp (-(1 / τ₁)))) =
      fun (m : ℕ) (q : ℝ × ℝ × ℝ × ℝ) ↦ (q.2.1, q.2.2.1, q.2.2.2,
        (w m + q.2.2.2 - (1 / τ₂) * q.2.2.1 - (1 / τ₃) * q.2.1 - (1 / τ₄) * q.1) *
          Real.exp (-(1 / τ₁))) := by
    funext m ⟨q1, q2, q3, q4⟩
    rw [← hτ₂, ← hτ₃, ← hτ₄]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    ring
  rw [hfun]

/-- Every `k ≥ 0` step of `Papers.arxiv_1612_08591.integroDiffFixedWeightsSeq` satisfies the
fixed-weight discrete recurrence (for any $\tau_1 \neq 0$ and $\tau_5 \in \mathbb{R}$). -/
theorem integroDiffFixedWeightsSeq_eq_step (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (τ₅ : ℝ)
    (w gInit : ℤ → ℝ) (k : ℕ) :
    integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((k : ℤ) + 1) =
      integroDiffFixedWeightsStep τ₁ hτ₁ τ₅ w
        (integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit) k := by
  let step : ℕ → ℝ × ℝ × ℝ × ℝ :=
    Nat.rec (gInit (-3), gInit (-2), gInit (-1), gInit 0) fun m q ↦
      (q.2.1, q.2.2.1, q.2.2.2,
        (w m + q.2.2.2 + (0.5 : ℝ) * τ₅ * q.2.2.1 + (0.3 : ℝ) * τ₅ * q.2.1 +
          (0.2 : ℝ) * τ₅ * q.1) * Real.exp (-(1 / τ₁)))
  have hval : ∀ m : ℕ,
      (step m).2.2.2 = integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit (m : ℤ) ∧
      (step m).2.2.1 = integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((m : ℤ) - 1) ∧
      (step m).2.1 = integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((m : ℤ) - 2) ∧
      (step m).1 = integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((m : ℤ) - 3) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [step, integroDiffFixedWeightsSeq]
      · simp [step, integroDiffFixedWeightsSeq]
      · simp [step, integroDiffFixedWeightsSeq]
      · simp [step, integroDiffFixedWeightsSeq]
    | succ m ih =>
      have hms : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := Int.natCast_nonneg (m + 1)
      have hto1 : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := Int.toNat_natCast (m + 1)
      have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
      have hm3 : ((m + 1 : ℕ) : ℤ) - 3 = (m : ℤ) - 2 := by omega
      refine ⟨?_, hm1 ▸ ih.1, hm2 ▸ ih.2.1, hm3 ▸ ih.2.2.1⟩
      dsimp only [integroDiffFixedWeightsSeq]
      simp only [hms, ↓reduceIte, hto1]
      rfl
  have hto1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  change (step ((k : ℤ) + 1).toNat).2.2.2 =
    (w k + integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit k +
      (0.5 : ℝ) * τ₅ * integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((k : ℤ) - 1) +
      (0.3 : ℝ) * τ₅ * integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((k : ℤ) - 2) +
      (0.2 : ℝ) * τ₅ * integroDiffFixedWeightsSeq τ₁ hτ₁ τ₅ w gInit ((k : ℤ) - 3)) *
      Real.exp (-(1 / τ₁))
  rw [hto1, ← (hval k).1, ← (hval k).2.1, ← (hval k).2.2.1, ← (hval k).2.2.2]

end IntegroDiffDiscrete

section Witnesses

/-- **Intended-domain non-vacuity witness** for the integro-differential Banister model: with
$\tau_1 = 2 > 0$, $\tau_5 = 1 \neq 0$, a continuous finite-memory kernel satisfying
`Papers.arxiv_1612_08591.HasCompactLagKernel`, continuous training load $w(t)$, and $g(0) = 0$,
there exists a continuous solution with $g(1) \neq 0$, while the fixed-weight discrete sequence
matches the
corresponding three-delay sequence and takes nontrivial values. -/
theorem exists_nontrivial_integroDiffBanisterSol_witness :
    ∃ (δ : ℝ → ℝ → ℝ) (w g : ℝ → ℝ),
      ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0) ∧
      HasCompactLagKernel δ ∧ ContinuousOn w (Ici 0) ∧ w 0 = 0 ∧
      IsIntegroDiffBanisterSol 2 1 δ w g ∧ g 0 = 0 ∧ g 1 ≠ 0 ∧
      integroDiffFixedWeightsSeq 2 (by norm_num) 1 (fun i : ℤ ↦ if i = 1 then 1 else 0) 0 2 =
        threeDelayDiscrete 2 (-2) (-(10 / 3)) (-5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (fun i : ℤ ↦ if i = 1 then 1 else 0) 0 2 ∧
      integroDiffFixedWeightsSeq 2 (by norm_num) 1
        (fun i : ℤ ↦ if i = 1 then 1 else 0) 0 2 ≠ 0 := by
  have hτ₁ : (2 : ℝ) ≠ 0 := by norm_num
  have hτ₂ : (-2 : ℝ) ≠ 0 := by norm_num
  have hτ₃ : (-(10 / 3 : ℝ)) ≠ 0 := by norm_num
  have hτ₄ : (-5 : ℝ) ≠ 0 := by norm_num
  let δ : ℝ → ℝ → ℝ := fun t s ↦ max 0 (4 - (t - s))
  have hδ_cont : ContinuousOn δ.uncurry (Ici 0 ×ˢ Ici 0) := Continuous.continuousOn (by fun_prop)
  have hδ_lag : HasCompactLagKernel δ := by
    intro t s hs
    simp only [δ, max_eq_left_iff]
    linarith
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let w : ℝ → ℝ := fun t ↦ 2 * t + (1 / 2 : ℝ) * t ^ 2 - ∫ s in (0 : ℝ)..t, δ t s * g s
  have hw_cont : ContinuousOn w (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ 2 * t + (1 / 2 : ℝ) * t ^ 2) (Ici 0) :=
      Continuous.continuousOn (by fun_prop)
    have h2 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, δ t s * g s) (Ici 0) :=
      continuousOn_integroDiff_integral hδ_cont (Continuous.continuousOn (by fun_prop))
    exact h1.sub h2
  have hw0 : w 0 = 0 := by simp [w]
  have hg_sol : IsIntegroDiffBanisterSol 2 1 δ w g := by
    refine ⟨hτ₁, Continuous.continuousOn (by fun_prop), fun t _ ↦ ?_⟩
    have hd : HasDerivAt g (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp only [g, w]
    norm_num
  let wd : ℤ → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hseq_eq : integroDiffFixedWeightsSeq 2 hτ₁ 1 wd 0 2 =
      threeDelayDiscrete 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0 2 :=
    integroDiffFixedWeightsSeq_eq_threeDelayDiscrete (τ₁ := 2) (τ₂ := -2) (τ₃ := -(10 / 3))
      (τ₄ := -5) (τ₅ := 1) hτ₁ hτ₂ hτ₃ hτ₄ (by norm_num) (by norm_num) (by norm_num) wd 0 2
  have hseq_ne : integroDiffFixedWeightsSeq 2 hτ₁ 1 wd 0 2 ≠ 0 := by
    have h1 : integroDiffFixedWeightsSeq 2 hτ₁ 1 wd 0 1 = 0 := by
      have hs0 := integroDiffFixedWeightsSeq_eq_step 2 hτ₁ 1 wd 0 0
      have hz : ∀ j ≤ 0, integroDiffFixedWeightsSeq 2 hτ₁ 1 wd 0 j = 0 :=
        fun j hj ↦ integroDiffFixedWeightsSeq_of_nonpos 2 hτ₁ 1 wd 0 hj
      simpa [integroDiffFixedWeightsStep_def, wd, hz 0 le_rfl, hz (-1) (by omega),
        hz (-2) (by omega), hz (-3) (by omega)] using hs0
    have h2 : integroDiffFixedWeightsSeq 2 hτ₁ 1 wd 0 2 = Real.exp (-(1 / 2)) := by
      have hs1 := integroDiffFixedWeightsSeq_eq_step 2 hτ₁ 1 wd 0 1
      have hz : ∀ j ≤ 0, integroDiffFixedWeightsSeq 2 hτ₁ 1 wd 0 j = 0 :=
        fun j hj ↦ integroDiffFixedWeightsSeq_of_nonpos 2 hτ₁ 1 wd 0 hj
      simpa [integroDiffFixedWeightsStep_def, wd, h1, hz 0 le_rfl, hz (-1) (by omega),
        hz (-2) (by omega)] using hs1
    rw [h2]
    exact Real.exp_ne_zero _
  exact ⟨δ, w, g, hδ_cont, hδ_lag, hw_cont, hw0, hg_sol, by simp [g],
    by norm_num [g], hseq_eq, hseq_ne⟩

end Witnesses

end Papers.arxiv_1612_08591
