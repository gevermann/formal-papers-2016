module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Matabuena and Rosana Rodríguez-López, "A new approach to predict changes in physical
condition: A new extension of the classical Banister model", arXiv:1612.08591v1 (2016-12-24),
https://arxiv.org/abs/1612.08591. Original paper copyright (c) 2016 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_1612_08591.DampedHelpers

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical and One-Delay Banister Models

Formalization of Section 2 of Matabuena and Rodríguez-López (arXiv:1612.08591v1): the classical
Banister differential equation, its one-delay extension Eq. (1), Theorem 1 on step-interval
variation of constants, reduction to `[0, 1]`, global variation-of-constants equivalence,
method-of-steps global well-posedness, bridge to `PaperLib.ODE.IsGlobalRetardedSol` for constant
training loads, and discrete approximation recurrences Eq. (2).

## Main declarations

* Classical Banister model: `Papers.arxiv_1612_08591.IsClassicalBanisterSol`,
  `Papers.arxiv_1612_08591.isClassicalBanisterSol_iff`,
  `Papers.arxiv_1612_08591.classicalBanisterSol_iff_integral`,
  `Papers.arxiv_1612_08591.classicalBanisterSol_eq_integral_of_zero`,
  `Papers.arxiv_1612_08591.classicalBanisterDiscrete`,
  `Papers.arxiv_1612_08591.classicalBanisterDiscrete_eq_Ico_one`, and line 118 counterexamples
  `Papers.arxiv_1612_08591.classicalBanister_line118_counterexample` and
  `Papers.arxiv_1612_08591.classicalBanister_line118_middle_not_sol`.
* One-delay DDE Eq. (1) and Theorem 1: `Papers.arxiv_1612_08591.IsOneDelayBanisterSol`,
  `Papers.arxiv_1612_08591.isOneDelayBanisterSol_iff`,
  `Papers.arxiv_1612_08591.isOneDelayBanisterSol_iff_step_integral`,
  `Papers.arxiv_1612_08591.oneDelayBanister_step_eq_of_isOneDelayBanisterSol`,
  `Papers.arxiv_1612_08591.oneDelayBanister_eqOn_unit_interval`,
  `Papers.arxiv_1612_08591.isOneDelayBanisterSol_iff_global_integral`,
  `Papers.arxiv_1612_08591.oneDelayBanister_eq_global_integral_of_zero`.
* Global well-posedness and `RetardedEquation` bridge:
  `Papers.arxiv_1612_08591.oneDelayBanisterField`,
  `Papers.arxiv_1612_08591.existsUnique_isOneDelayBanisterSol`,
  `Papers.arxiv_1612_08591.isRetardedLipschitz_oneDelayBanisterField`,
  `Papers.arxiv_1612_08591.isOneDelayBanisterSol_const_iff_isGlobalRetardedSol`.
* Discrete recurrence and Eq. (2): `Papers.arxiv_1612_08591.oneDelayDiscrete`,
  `Papers.arxiv_1612_08591.oneDelayDiscrete_eq_step`,
  `Papers.arxiv_1612_08591.oneDelayDiscrete_rec_step_eq`,
  `Papers.arxiv_1612_08591.oneDelayDiscrete_iff_sum`,
  `Papers.arxiv_1612_08591.oneDelayDiscrete_eq_difer`.
* Intended-domain witness: `Papers.arxiv_1612_08591.exists_nontrivial_oneDelayBanisterSol_witness`.

## Source correspondence

* Section 2 (lines 114–177) of `Banister_AMC.tex` (`arXiv:1612.08591v1`):
  - Lines 116–122: `Papers.arxiv_1612_08591.IsClassicalBanisterSol`,
    `Papers.arxiv_1612_08591.classicalBanisterSol_iff_integral`,
    `Papers.arxiv_1612_08591.classicalBanisterDiscrete`,
    `Papers.arxiv_1612_08591.classicalBanisterDiscrete_eq_Ico_one`.
  - Eq. (1) (line 128): `Papers.arxiv_1612_08591.IsOneDelayBanisterSol`.
  - Theorem 1 (lines 131–136): `Papers.arxiv_1612_08591.isOneDelayBanisterSol_iff_step_integral`.
  - Lines 139–176 (including Eq. (2)):
    `Papers.arxiv_1612_08591.oneDelayBanister_step_eq_of_isOneDelayBanisterSol`,
    `Papers.arxiv_1612_08591.oneDelayBanister_eqOn_unit_interval`,
    `Papers.arxiv_1612_08591.isOneDelayBanisterSol_iff_global_integral`,
    `Papers.arxiv_1612_08591.oneDelayBanister_eq_global_integral_of_zero`,
    `Papers.arxiv_1612_08591.oneDelayDiscrete_rec_step_eq`,
    `Papers.arxiv_1612_08591.oneDelayDiscrete_iff_sum`,
    `Papers.arxiv_1612_08591.oneDelayDiscrete_eq_difer`.

## Formalization notes

* `Banister_AMC.tex`, Section 2, line 118: the middle formula omits the exponential factor
  $e^{-\frac{1}{\tau_1} t}$ multiplying $g(0)$ and equates the result to the zero-initial-value
  integral (contrast lines 164, 229, 309). Counterexamples for nonzero `g 0` and the repaired
  general equivalence are proved in
  `Papers.arxiv_1612_08591.classicalBanister_line118_counterexample`,
  `Papers.arxiv_1612_08591.classicalBanister_line118_middle_not_sol`, and
  `Papers.arxiv_1612_08591.classicalBanisterSol_iff_integral`.
-/

@[expose] public section

open Filter MeasureTheory ODE Real Set
open scoped Topology

namespace Papers.arxiv_1612_08591

section ClassicalBanister

/-- A function $g \colon \mathbb{R} \to \mathbb{R}$ solves the classical Banister ODE
$g'(t) = -\frac{1}{\tau_1} g(t) + w(t)$ on $[0, \infty)$ when $\tau_1 \neq 0$, $g$ is continuous
on $[0, \infty)$, and $g$ satisfies the derivative equation within $[0, \infty)$ at every
$t \ge 0$. -/
def IsClassicalBanisterSol (τ₁ : ℝ) (w g : ℝ → ℝ) : Prop :=
  τ₁ ≠ 0 ∧ ContinuousOn g (Ici 0) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt g (-(1 / τ₁) * g t + w t) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_1612_08591.IsClassicalBanisterSol`. -/
lemma isClassicalBanisterSol_def (τ₁ : ℝ) (w g : ℝ → ℝ) :
    IsClassicalBanisterSol τ₁ w g = (τ₁ ≠ 0 ∧ ContinuousOn g (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt g (-(1 / τ₁) * g t + w t) (Ici 0) t) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.IsClassicalBanisterSol`. -/
@[simp, grind =]
lemma isClassicalBanisterSol_iff (τ₁ : ℝ) (w g : ℝ → ℝ) :
    IsClassicalBanisterSol τ₁ w g ↔ τ₁ ≠ 0 ∧ ContinuousOn g (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt g (-(1 / τ₁) * g t + w t) (Ici 0) t := Iff.rfl

/-- Nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsClassicalBanisterSol`. -/
lemma IsClassicalBanisterSol.tau_ne_zero {τ₁ : ℝ} {w g : ℝ → ℝ}
    (hg : IsClassicalBanisterSol τ₁ w g) : τ₁ ≠ 0 := hg.1

/-- Continuity on $[0, \infty)$ of a classical Banister solution. -/
lemma IsClassicalBanisterSol.continuousOn {τ₁ : ℝ} {w g : ℝ → ℝ}
    (hg : IsClassicalBanisterSol τ₁ w g) : ContinuousOn g (Ici 0) := hg.2.1

/-- Forward derivative within $[0, \infty)$ of a classical Banister solution. -/
lemma IsClassicalBanisterSol.hasDerivWithinAt {τ₁ : ℝ} {w g : ℝ → ℝ}
    (hg : IsClassicalBanisterSol τ₁ w g) :
    ∀ t ∈ Ici 0, HasDerivWithinAt g (-(1 / τ₁) * g t + w t) (Ici 0) t := hg.2.2

/-- Two-sided derivative of a classical Banister solution at every $t > 0$. -/
theorem IsClassicalBanisterSol.hasDerivAt {τ₁ : ℝ} {w g : ℝ → ℝ}
    (hg : IsClassicalBanisterSol τ₁ w g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (-(1 / τ₁) * g t + w t) t :=
  (hg.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- **Classical Banister variation-of-constants equivalence**: for any $\tau_1 \neq 0$ and
functions $w, g$ continuous on $[0, \infty)$, $g$ solves the classical Banister ODE iff
$g(t) = g(0) e^{-\frac{1}{\tau_1} t} + \int_0^t w(s) e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s$
for all $t \ge 0$. -/
theorem classicalBanisterSol_iff_integral {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    IsClassicalBanisterSol τ₁ w g ↔ ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
      ∫ s in (0 : ℝ)..t, w s * Real.exp (-(1 / τ₁) * (t - s)) := by
  refine ⟨fun hsol ↦ (hasDerivWithinAt_damped_sol_iff_global_integral hw hg).mp hsol.2.2,
    fun hint ↦ ⟨hτ₁, hg, (hasDerivWithinAt_damped_sol_iff_global_integral hw hg).mpr hint⟩⟩

/-- When $g(0) = 0$, a classical Banister solution reduces to the pure convolution integral
$g(t) = \int_0^t w(s) e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s$. -/
theorem classicalBanisterSol_eq_integral_of_zero {τ₁ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hsol : IsClassicalBanisterSol τ₁ w g)
    (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    g t = ∫ s in (0 : ℝ)..t, w s * Real.exp (-(1 / τ₁) * (t - s)) := by
  rw [(classicalBanisterSol_iff_integral hsol.tau_ne_zero hw hsol.continuousOn).mp hsol t ht,
    hg0, zero_mul, zero_add]

/-- **Nonzero initial-value counterexample to the undamped-initial-value integral formula**: with
$\tau_1 = 1$ and $w \equiv 0$, $g(t) = e^{-t}$ solves the classical Banister ODE with $g(0) = 1$,
yet neither $g(t) = g(0) + \int_0^t w(s) e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s$ nor
$g(t) = \int_0^t w(s) e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s$ holds for all $t \ge 0$. -/
theorem classicalBanister_line118_counterexample :
    ∃ (τ₁ : ℝ) (w g : ℝ → ℝ), τ₁ ≠ 0 ∧ ContinuousOn w (Ici 0) ∧
      IsClassicalBanisterSol τ₁ w g ∧
      (∃ t ≥ 0, g t ≠ g 0 + ∫ s in (0 : ℝ)..t, w s * Real.exp (-(1 / τ₁) * (t - s))) ∧
      (∃ t ≥ 0, g t ≠ ∫ s in (0 : ℝ)..t, w s * Real.exp (-(1 / τ₁) * (t - s))) := by
  refine ⟨1, fun _ ↦ 0, fun t ↦ Real.exp (-t), one_ne_zero, continuousOn_const,
    ⟨one_ne_zero, Continuous.continuousOn (by fun_prop), fun t _ ↦ ?_⟩,
    ⟨1, zero_le_one, ?_⟩, ⟨0, le_rfl, ?_⟩⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    exact hd.hasDerivWithinAt.congr_deriv (by simp)
  · simp [ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))]
  · simp

/-- **Non-solution counterexample for the undamped-initial-value formula**: any function $g$
satisfying $g(t) = g(0) + \int_0^t w(s) e^{-(t - s)}\,\mathrm{d}s$ for all $t \ge 0$ with
$\tau_1 = 1$, $w \equiv 0$, and $g(0) = 1$ is constant $1$ on $[0, \infty)$ and therefore does
not solve the classical Banister ODE. -/
theorem classicalBanister_line118_middle_not_sol {g : ℝ → ℝ} (hg0 : g 0 = 1)
    (hmid : ∀ t ≥ 0, g t = g 0 +
      ∫ s in (0 : ℝ)..t, (fun _ : ℝ ↦ (0 : ℝ)) s * Real.exp (-(1 / 1) * (t - s))) :
    ¬ IsClassicalBanisterSol 1 (fun _ ↦ 0) g := by
  intro hsol
  have h1 := (classicalBanisterSol_iff_integral one_ne_zero continuousOn_const
    hsol.continuousOn).mp hsol 1 zero_le_one
  have hm := hmid 1 zero_le_one
  simp [hg0] at h1 hm
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Discrete approximation for the classical Banister model (for $\tau_1 \neq 0$):
$g(n) = \sum_{i = 0}^{n - 1} w(i) e^{-\frac{1}{\tau_1}(n - i)}$. -/
noncomputable def classicalBanisterDiscrete (τ₁ : ℝ) (_hτ₁ : τ₁ ≠ 0) (w : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑ i ∈ Finset.Ico 0 n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.classicalBanisterDiscrete`. -/
lemma classicalBanisterDiscrete_def (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (w : ℤ → ℝ) (n : ℤ) :
    classicalBanisterDiscrete τ₁ hτ₁ w n =
      ∑ i ∈ Finset.Ico 0 n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := rfl

/-- Evaluation of `Papers.arxiv_1612_08591.classicalBanisterDiscrete` at $n \le 0$. -/
@[simp, grind =]
lemma classicalBanisterDiscrete_of_nonpos (τ₁ : ℝ) (hτ₁ : τ₁ ≠ 0) (w : ℤ → ℝ) {n : ℤ}
    (hn : n ≤ 0) :
    classicalBanisterDiscrete τ₁ hτ₁ w n = 0 := by
  simp [classicalBanisterDiscrete, Finset.Ico_eq_empty_of_le hn]

/-- When $w(0) = 0$, the index $i = 0$ vanishes so
`Papers.arxiv_1612_08591.classicalBanisterDiscrete` equals the sum over $1 \le i < n$. -/
theorem classicalBanisterDiscrete_eq_Ico_one {τ₁ : ℝ} (hτ₁ : τ₁ ≠ 0) {w : ℤ → ℝ} (hw0 : w 0 = 0)
    (n : ℤ) :
    classicalBanisterDiscrete τ₁ hτ₁ w n =
      ∑ i ∈ Finset.Ico 1 n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
  rcases le_or_gt n 0 with hn | hn
  · simp [hn, Finset.Ico_eq_empty_of_le (hn.trans zero_le_one)]
  · rw [classicalBanisterDiscrete,
      ← Finset.Ico_union_Ico_eq_Ico (zero_le_one : (0 : ℤ) ≤ 1) hn,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 1 n)]
    have h01 : Finset.Ico (0 : ℤ) 1 = {0} := by ext k; simp; omega
    simp [h01, hw0]

end ClassicalBanister

section OneDelayODE

/-- A function $g \colon \mathbb{R} \to \mathbb{R}$ solves the one-delay Banister delay
differential equation
$$g'(t) = -\frac{1}{\tau_1} g(t) - \frac{1}{\tau_2} g(t - 1) + w(t)$$
on $[0, \infty)$ when $\tau_1, \tau_2 \neq 0$, $g$ is continuous on $[-1, \infty)$, and $g$
satisfies the derivative equation within $[0, \infty)$ at every $t \ge 0$. -/
def IsOneDelayBanisterSol (τ₁ τ₂ : ℝ) (w g : ℝ → ℝ) : Prop :=
  τ₁ ≠ 0 ∧ τ₂ ≠ 0 ∧ ContinuousOn g (Ici (-1)) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt g (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) + w t) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_1612_08591.IsOneDelayBanisterSol`. -/
lemma isOneDelayBanisterSol_def (τ₁ τ₂ : ℝ) (w g : ℝ → ℝ) :
    IsOneDelayBanisterSol τ₁ τ₂ w g = (τ₁ ≠ 0 ∧ τ₂ ≠ 0 ∧ ContinuousOn g (Ici (-1)) ∧
      ∀ t ∈ Ici 0,
        HasDerivWithinAt g (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) + w t) (Ici 0) t) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.IsOneDelayBanisterSol`. -/
@[simp, grind =]
lemma isOneDelayBanisterSol_iff (τ₁ τ₂ : ℝ) (w g : ℝ → ℝ) :
    IsOneDelayBanisterSol τ₁ τ₂ w g ↔ τ₁ ≠ 0 ∧ τ₂ ≠ 0 ∧ ContinuousOn g (Ici (-1)) ∧
      ∀ t ∈ Ici 0,
        HasDerivWithinAt g (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) + w t) (Ici 0) t := Iff.rfl

/-- First nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsOneDelayBanisterSol`. -/
lemma IsOneDelayBanisterSol.tau₁_ne_zero {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hg : IsOneDelayBanisterSol τ₁ τ₂ w g) : τ₁ ≠ 0 := hg.1

/-- Second nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsOneDelayBanisterSol`. -/
lemma IsOneDelayBanisterSol.tau₂_ne_zero {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hg : IsOneDelayBanisterSol τ₁ τ₂ w g) : τ₂ ≠ 0 := hg.2.1

/-- Continuity on $[-1, \infty)$ of a one-delay Banister solution. -/
lemma IsOneDelayBanisterSol.continuousOn {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hg : IsOneDelayBanisterSol τ₁ τ₂ w g) : ContinuousOn g (Ici (-1)) := hg.2.2.1

/-- Forward derivative within $[0, \infty)$ of a one-delay Banister solution. -/
lemma IsOneDelayBanisterSol.hasDerivWithinAt {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hg : IsOneDelayBanisterSol τ₁ τ₂ w g) :
    ∀ t ∈ Ici 0,
      HasDerivWithinAt g (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) + w t) (Ici 0) t := hg.2.2.2

/-- Two-sided derivative of a one-delay Banister solution at every $t > 0$. -/
theorem IsOneDelayBanisterSol.hasDerivAt {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hg : IsOneDelayBanisterSol τ₁ τ₂ w g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) + w t) t :=
  (hg.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma continuousOn_delayed_forcing {τ₂ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici (-1))) :
    ContinuousOn (fun s ↦ w s - (1 / τ₂) * g (s - 1)) (Ici 0) :=
  hw.sub (continuousOn_const.mul (hg.comp (Continuous.continuousOn (by fun_prop))
    fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith))

private lemma deriv_rhs_eq_forcing {τ₁ τ₂ : ℝ} (w g : ℝ → ℝ) (t : ℝ) :
    -(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) + w t =
      -(1 / τ₁) * g t + (w t - (1 / τ₂) * g (t - 1)) := by ring

/-- Autonomous retarded vector field on history segments for the one-delay Banister equation
with $\tau_1, \tau_2 \neq 0$ and constant training load $w_0$. -/
noncomputable def oneDelayBanisterField (τ₁ τ₂ : ℝ) (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0) (w₀ : ℝ)
    (ψ : ℝ → ℝ) : ℝ :=
  -(1 / τ₁) * ψ 0 - (1 / τ₂) * ψ (-1) + w₀

/-- Definitional unfolding of `Papers.arxiv_1612_08591.oneDelayBanisterField`. -/
lemma oneDelayBanisterField_def (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w₀ : ℝ)
    (ψ : ℝ → ℝ) :
    oneDelayBanisterField τ₁ τ₂ hτ₁ hτ₂ w₀ ψ =
      -(1 / τ₁) * ψ 0 - (1 / τ₂) * ψ (-1) + w₀ := rfl

/-- **Retarded Lipschitz property for the autonomous one-delay Banister field**: when $\tau_1,
\tau_2 \neq 0$ and $w$ is a constant $w_0$, the history functional $\psi \mapsto
-\frac{1}{\tau_1} \psi(0) - \frac{1}{\tau_2} \psi(-1) + w_0$ is Lipschitz on
$C([-1, 0], \mathbb{R})$ with constant $|\tau_1^{-1}| + |\tau_2^{-1}|$. -/
theorem isRetardedLipschitz_oneDelayBanisterField {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (w₀ : ℝ) :
    IsRetardedLipschitz (oneDelayBanisterField τ₁ τ₂ hτ₁ hτ₂ w₀) 1 (|1 / τ₁| + |1 / τ₂|) := by
  refine ⟨by positivity, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  have hsub_cont : ContinuousOn (φ₁ - φ₂) (Icc (-1 : ℝ) 0) := h₁.sub h₂
  have h0 : |φ₁ 0 - φ₂ 0| ≤ historySupNorm 1 (φ₁ - φ₂) := by
    simpa [Real.norm_eq_abs] using norm_apply_le_historySupNorm hsub_cont ⟨by norm_num, le_rfl⟩
  have hneg1 : |φ₁ (-1) - φ₂ (-1)| ≤ historySupNorm 1 (φ₁ - φ₂) := by
    simpa [Real.norm_eq_abs] using norm_apply_le_historySupNorm hsub_cont ⟨le_rfl, by norm_num⟩
  have hdiff : oneDelayBanisterField τ₁ τ₂ hτ₁ hτ₂ w₀ φ₁ -
      oneDelayBanisterField τ₁ τ₂ hτ₁ hτ₂ w₀ φ₂ =
      (-(1 / τ₁)) * (φ₁ 0 - φ₂ 0) + (-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1)) := by
    dsimp only [oneDelayBanisterField]
    ring
  rw [Real.norm_eq_abs, hdiff]
  calc |(-(1 / τ₁)) * (φ₁ 0 - φ₂ 0) + (-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1))|
      ≤ |(-(1 / τ₁)) * (φ₁ 0 - φ₂ 0)| + |(-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1))| := abs_add_le _ _
    _ = |1 / τ₁| * |φ₁ 0 - φ₂ 0| + |1 / τ₂| * |φ₁ (-1) - φ₂ (-1)| := by
        simp [abs_mul, abs_neg]
    _ ≤ |1 / τ₁| * historySupNorm 1 (φ₁ - φ₂) + |1 / τ₂| * historySupNorm 1 (φ₁ - φ₂) := by
        gcongr
    _ = (|1 / τ₁| + |1 / τ₂|) * historySupNorm 1 (φ₁ - φ₂) := by ring

/-- **Bridge to `PaperLib.ODE.IsGlobalRetardedSol`**: for $\tau_1, \tau_2 \neq 0$ and constant
training load $w(t) = w_0$, a curve $g$ solves the one-delay Banister equation from initial history
$\varphi$ on $[-1, 0]$ iff it is a global retarded solution in the sense of
`PaperLib.ODE.IsGlobalRetardedSol`. -/
theorem isOneDelayBanisterSol_const_iff_isGlobalRetardedSol {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w₀ : ℝ) (φ g : ℝ → ℝ) :
    (IsOneDelayBanisterSol τ₁ τ₂ (fun _ ↦ w₀) g ∧ EqOn g φ (Icc (-1) 0)) ↔
      IsGlobalRetardedSol 1 (oneDelayBanisterField τ₁ τ₂ hτ₁ hτ₂ w₀) φ g := by
  simp only [isOneDelayBanisterSol_iff, isGlobalRetardedSol_iff, oneDelayBanisterField_def,
    historySegment_apply, add_zero, ← sub_eq_add_neg]
  exact ⟨fun ⟨⟨_, _, hcont, hderiv⟩, hinit⟩ ↦ ⟨hinit, hcont, hderiv⟩,
    fun ⟨hinit, hcont, hderiv⟩ ↦ ⟨⟨hτ₁, hτ₂, hcont, hderiv⟩, hinit⟩⟩

/-- **Step-interval variation-of-constants equivalence**: for $\tau_1, \tau_2 \neq 0$, $w$
continuous on $[0, \infty)$, and $g$ continuous on $[-1, \infty)$, $g$ solves the one-delay
Banister equation iff
$$g(t) e^{\frac{1}{\tau_1}(t - k)} - g(k) = \int_k^t \left[w(s) - \frac{1}{\tau_2} g(s - 1)\right]
e^{\frac{1}{\tau_1}(s - k)}\,\mathrm{d}s$$
for all $k \in \mathbb{N}$ and $t \in (k, k + 1]$. -/
theorem isOneDelayBanisterSol_iff_step_integral {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    {w g : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici (-1))) :
    IsOneDelayBanisterSol τ₁ τ₂ w g ↔
      ∀ k : ℕ, ∀ t ∈ Ioc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * (t - k)) - g k =
          ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp ((1 / τ₁) * (s - k)) := by
  have hF := continuousOn_delayed_forcing (τ₂ := τ₂) hw hg
  constructor
  · intro hsol k t ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsub : Icc (k : ℝ) t ⊆ Ici 0 := fun s hs ↦ hk0.trans hs.1
    have hg0 : ContinuousOn g (Icc (k : ℝ) t) :=
      hg.mono (hsub.trans (Ici_subset_Ici.mpr (by norm_num)))
    have hd : ∀ s ∈ Ici 0, HasDerivWithinAt g
        (-(1 / τ₁) * g s + (w s - (1 / τ₂) * g (s - 1))) (Ici 0) s := fun s hs ↦ by
      simpa only [deriv_rhs_eq_forcing] using hsol.hasDerivWithinAt s hs
    exact intervalIntegral_damped_sub_eq ht.1.le hk0 (hF.mono hsub) hg0 hd
  · intro hstep
    have hstep_Icc : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * t) - g k * Real.exp ((1 / τ₁) * k) =
          ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp ((1 / τ₁) * s) := by
      intro k t ht
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp
      · have hs0 := hstep k t ⟨hlt, ht.2⟩
        have hmul := congrArg (· * Real.exp ((1 / τ₁) * k)) hs0
        rw [sub_mul, ← intervalIntegral.integral_mul_const] at hmul
        refine Eq.trans ?_ (hmul.trans ?_)
        · rw [mul_assoc, ← Real.exp_add, show (1 / τ₁) * (t - k) + (1 / τ₁) * k = (1 / τ₁) * t
            by ring]
        · refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    have hglobal_k : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * t) = g 0 +
          ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp ((1 / τ₁) * s) := by
      intro k
      induction k with
      | zero =>
        intro t ht
        simpa using (sub_eq_iff_eq_add'.mp (hstep_Icc 0 t (by simpa using ht)))
      | succ k ih =>
        intro t ht
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk_mem : ((k : ℝ) + 1) ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
        have ih_top := ih ((k : ℝ) + 1) hk_mem
        have hk_succ : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        have ht' : t ∈ Icc ((k : ℝ) + 1) (((k : ℝ) + 1) + 1) := by simpa only [hk_succ] using ht
        have hstep_next := hstep_Icc (k + 1) t ht
        rw [hk_succ] at hstep_next
        have hcomb : ContinuousOn (fun s ↦ (w s - (1 / τ₂) * g (s - 1)) *
            Real.exp ((1 / τ₁) * s)) (Ici 0) :=
          hF.mul (Continuous.continuousOn (by fun_prop))
        have hsub1 : uIcc (0 : ℝ) ((k : ℝ) + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self
        have hsub2 : uIcc ((k : ℝ) + 1) t ⊆ Ici 0 := by
          rw [uIcc_of_le ht'.1]; exact fun s hs ↦ (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1).trans hs.1
        have hint1 : IntervalIntegrable (fun s ↦ (w s - (1 / τ₂) * g (s - 1)) *
            Real.exp ((1 / τ₁) * s)) volume 0 ((k : ℝ) + 1) :=
          (hcomb.mono hsub1).intervalIntegrable
        have hint2 : IntervalIntegrable (fun s ↦ (w s - (1 / τ₂) * g (s - 1)) *
            Real.exp ((1 / τ₁) * s)) volume ((k : ℝ) + 1) t :=
          (hcomb.mono hsub2).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        linarith
    have hint_all : ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
        ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) := by
      intro t ht
      let k : ℕ := Nat.floor t
      have hk_mem : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
      have hsub := hglobal_k k t hk_mem
      have hsub' : g t * Real.exp ((1 / τ₁) * (t - 0)) - g 0 =
          ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp ((1 / τ₁) * (s - 0)) := by
        simpa using sub_eq_iff_eq_add'.mpr hsub
      simpa using intervalIntegral_damped_eq_of_sub hsub'
    refine ⟨hτ₁, hτ₂, hg, fun t ht ↦ ?_⟩
    simpa only [deriv_rhs_eq_forcing] using
      hasDerivWithinAt_of_global_damped_integral hF hint_all ht

/-- Step-interval variation-of-constants formula: for $t \in (k, k + 1]$,
$$g(t) = g(k) e^{-\frac{1}{\tau_1}(t - k)} + \int_k^t \left[w(s) - \frac{1}{\tau_2} g(s - 1)\right]
e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s.$$ -/
theorem oneDelayBanister_step_eq_of_isOneDelayBanisterSol {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hsol : IsOneDelayBanisterSol τ₁ τ₂ w g) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (k : ℝ) ((k : ℝ) + 1)) :
    g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
      ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) :=
  intervalIntegral_damped_eq_of_sub
    ((isOneDelayBanisterSol_iff_step_integral hsol.tau₁_ne_zero hsol.tau₂_ne_zero hw
      hsol.continuousOn).mp hsol k t ht)

/-- Reduction on $[0, 1]$: if $g = 0$ on $[-1, 0]$, then for all $t \in [0, 1]$, the delayed term
$g(s - 1)$ vanishes and $g(t) = \int_0^t w(s) e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s$. -/
theorem oneDelayBanister_eqOn_unit_interval {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0))
    (hsol : IsOneDelayBanisterSol τ₁ τ₂ w g) (hinit : EqOn g 0 (Icc (-1) 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g t = ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) ∧
      g t = ∫ s in (0 : ℝ)..t, w s * Real.exp (-(1 / τ₁) * (t - s)) := by
  have hg0 : g 0 = 0 := hinit ⟨by norm_num, le_rfl⟩
  have heq1 : g t =
      ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [hg0]
    · have hs := oneDelayBanister_step_eq_of_isOneDelayBanisterSol hw hsol
        (k := 0) ⟨by simpa using ht0, by simpa using ht.2⟩
      simpa [hg0] using hs
  refine ⟨heq1, heq1.trans (intervalIntegral.integral_congr fun s hs ↦ ?_)⟩
  rw [uIcc_of_le ht.1] at hs
  have hs_delay : s - 1 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  rw [hinit hs_delay]
  simp

/-- **Global variation-of-constants equivalence**: for $\tau_1, \tau_2 \neq 0$, $w$ continuous on
$[0, \infty)$, and $g$ continuous on $[-1, \infty)$, $g$ solves the one-delay Banister equation iff
$$g(t) = g(0) e^{-\frac{1}{\tau_1} t} + \int_0^t \left[w(s) - \frac{1}{\tau_2} g(s - 1)\right]
e^{-\frac{1}{\tau_1}(t - s)}\,\mathrm{d}s \quad (t \ge 0).$$ -/
theorem isOneDelayBanisterSol_iff_global_integral {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    {w g : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici (-1))) :
    IsOneDelayBanisterSol τ₁ τ₂ w g ↔
      ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
        ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) := by
  have hF := continuousOn_delayed_forcing (τ₂ := τ₂) hw hg
  have hg0 : ContinuousOn g (Ici 0) := hg.mono (Ici_subset_Ici.mpr (by norm_num))
  refine ⟨fun hsol ↦ (hasDerivWithinAt_damped_sol_iff_global_integral hF hg0).mp ?_,
    fun hint ↦ ⟨hτ₁, hτ₂, hg, fun t ht ↦ ?_⟩⟩
  · intro t ht; simpa only [deriv_rhs_eq_forcing] using hsol.hasDerivWithinAt t ht
  · simpa only [deriv_rhs_eq_forcing] using
      (hasDerivWithinAt_damped_sol_iff_global_integral hF hg0).mpr hint t ht

/-- Global integral form of a one-delay Banister solution when $g(0) = 0$. -/
theorem oneDelayBanister_eq_global_integral_of_zero {τ₁ τ₂ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hsol : IsOneDelayBanisterSol τ₁ τ₂ w g)
    (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    g t = ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) := by
  rw [(isOneDelayBanisterSol_iff_global_integral hsol.tau₁_ne_zero hsol.tau₂_ne_zero hw
    hsol.continuousOn).mp hsol t ht, hg0, zero_mul, zero_add]

end OneDelayODE

section MethodOfSteps

private noncomputable def oneDelayStepFn (τ₁ τ₂ : ℝ) (w φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => φ
  | k + 1 => fun t ↦ if t ≤ (k : ℝ) then oneDelayStepFn τ₁ τ₂ w φ k t else
      oneDelayStepFn τ₁ τ₂ w φ k k * Real.exp (-(1 / τ₁) * (t - k)) +
        ∫ s in (k : ℝ)..t,
          (w s - (1 / τ₂) * oneDelayStepFn τ₁ τ₂ w φ k (s - 1)) * Real.exp (-(1 / τ₁) * (t - s))

private lemma oneDelayStepFn_agree {τ₁ τ₂ : ℝ} {w φ : ℝ → ℝ} (k : ℕ) {t : ℝ}
    (ht : t ≤ (k : ℝ)) :
    oneDelayStepFn τ₁ τ₂ w φ (k + 1) t = oneDelayStepFn τ₁ τ₂ w φ k t := by
  simp [oneDelayStepFn, ht]

private lemma oneDelayStepFn_continuousOn {τ₁ τ₂ : ℝ} {w φ : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hφ : ContinuousOn φ (Icc (-1) 0)) (k : ℕ) :
    ContinuousOn (oneDelayStepFn τ₁ τ₂ w φ k) (Icc (-1) (k : ℝ)) := by
  induction k with
  | zero => simpa [oneDelayStepFn] using hφ
  | succ k ih =>
    let prev := oneDelayStepFn τ₁ τ₂ w φ k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hdelay_cont : ContinuousOn (fun s ↦ (w s - (1 / τ₂) * prev (s - 1)) *
        Real.exp ((1 / τ₁) * s)) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
      have hw_Icc : ContinuousOn w (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        hw.mono fun s hs ↦ hk0.trans hs.1
      have hp_Icc : ContinuousOn (fun s ↦ prev (s - 1)) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        ih.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨by linarith [hs.1, hk0], by linarith [hs.2]⟩
      exact (hw_Icc.sub (continuousOn_const.mul hp_Icc)).mul
        (Continuous.continuousOn (by fun_prop))
    have hint_on : IntegrableOn (fun s ↦ (w s - (1 / τ₂) * prev (s - 1)) *
        Real.exp ((1 / τ₁) * s)) (uIcc (k : ℝ) ((k : ℝ) + 1)) volume := by
      rw [uIcc_of_le hk_le]; exact hdelay_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun t ↦ ∫ s in (k : ℝ)..t,
        (w s - (1 / τ₂) * prev (s - 1)) * Real.exp ((1 / τ₁) * s)) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
      have hp0 := intervalIntegral.continuousOn_primitive_interval hint_on
      rwa [uIcc_of_le hk_le] at hp0
    let rhs : ℝ → ℝ := fun t ↦ Real.exp (-(1 / τ₁) * t) * (prev k * Real.exp ((1 / τ₁) * k) +
      ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * prev (s - 1)) * Real.exp ((1 / τ₁) * s))
    have hrhs_cont : ContinuousOn rhs (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add hprim)
    have hrhs_eq : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        rhs t = prev k * Real.exp (-(1 / τ₁) * (t - k)) + ∫ s in (k : ℝ)..t,
          (w s - (1 / τ₂) * prev (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) := by
      intro t _
      dsimp only [rhs]
      rw [mul_add, ← intervalIntegral.integral_const_mul (Real.exp (-(1 / τ₁) * t)),
        mul_left_comm (Real.exp _), ← Real.exp_add]
      congr 1
      · congr 2; ring
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    have hright : ContinuousOn (oneDelayStepFn τ₁ τ₂ w φ (k + 1)) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      hrhs_cont.congr fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hlt
        · simp [oneDelayStepFn, prev, hrhs_eq _ ht]
        · have hnot : ¬ t ≤ (k : ℝ) := not_le.mpr hlt
          simp [oneDelayStepFn, prev, hnot, hrhs_eq t ht]
    have hleft : ContinuousOn (oneDelayStepFn τ₁ τ₂ w φ (k + 1)) (Icc (-1) (k : ℝ)) :=
      ih.congr fun t ht ↦ by simp [oneDelayStepFn, ht.2]
    have hpush : (Icc (-1) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1)) =
        Icc (-1) (((k + 1 : ℕ) : ℝ)) := by
      push_cast
      exact Icc_union_Icc_eq_Icc (by linarith [hk0]) hk_le
    rw [← hpush]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

private lemma oneDelayStepFn_mono {τ₁ τ₂ : ℝ} {w φ : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : t ≤ (m : ℝ)) :
    oneDelayStepFn τ₁ τ₂ w φ n t = oneDelayStepFn τ₁ τ₂ w φ m t := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases hmn.eq_or_lt with rfl | hlt
    · rfl
    · have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      rw [oneDelayStepFn_agree n (ht.trans hm_le), ih (Nat.lt_succ_iff.mp hlt)]

/-- **Global existence and uniqueness for the one-delay Banister model** via the method of steps:
for $\tau_1, \tau_2 \neq 0$, $w$ continuous on $[0, \infty)$, and $\varphi$ continuous on $[-1, 0]$,
there exists a unique continuous solution $g$ on $[-1, \infty)$ agreeing with $\varphi$ on $[-1, 0]$
and solving the one-delay Banister equation on $[0, \infty)$. -/
theorem existsUnique_isOneDelayBanisterSol {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    {w φ : ℝ → ℝ} (hw : ContinuousOn w (Ici 0)) (hφ : ContinuousOn φ (Icc (-1) 0)) :
    ∃ g : ℝ → ℝ, EqOn g φ (Icc (-1) 0) ∧ IsOneDelayBanisterSol τ₁ τ₂ w g ∧
      ∀ h : ℝ → ℝ, EqOn h φ (Icc (-1) 0) → IsOneDelayBanisterSol τ₁ τ₂ w h →
        EqOn h g (Ici (-1)) := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then φ t else oneDelayStepFn τ₁ τ₂ w φ (Nat.floor t + 1) t
  have hg_init : EqOn g φ (Icc (-1) 0) := fun t ht ↦ by simp [g, ht.2]
  have hg_agree : ∀ m : ℕ, EqOn g (oneDelayStepFn τ₁ τ₂ w φ m) (Icc (-1) (m : ℝ)) := by
    intro m t ht
    by_cases ht0 : t ≤ 0
    · simp only [g, ht0, ↓reduceIte]
      exact (oneDelayStepFn_mono (Nat.zero_le m) (Nat.cast_zero (R := ℝ).symm ▸ ht0)).symm
    · simp only [g, ht0, ↓reduceIte]
      have hlt_floor : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      rcases le_or_gt (Nat.floor t + 1) m with hkm | hmk
      · exact (oneDelayStepFn_mono hkm (by exact_mod_cast hlt_floor.le)).symm
      · exact oneDelayStepFn_mono hmk.le ht.2
  have hg_cont : ContinuousOn g (Ici (-1)) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    have hcont_m := (oneDelayStepFn_continuousOn (τ₁ := τ₁) (τ₂ := τ₂) hw hφ m).congr
      fun s hs ↦ hg_agree m hs
    exact (hcont_m t ⟨ht, hm.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hm)
  have hg_step : ∀ k : ℕ, ∀ t ∈ Ioc (k : ℝ) ((k : ℝ) + 1),
      g t * Real.exp ((1 / τ₁) * (t - k)) - g k =
        ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp ((1 / τ₁) * (s - k)) := by
    intro k t ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht_nle : ¬ t ≤ (k : ℝ) := not_le.mpr ht.1
    have hgt : g t = oneDelayStepFn τ₁ τ₂ w φ (k + 1) t :=
      hg_agree (k + 1) ⟨by linarith [hk0, ht.1], by push_cast; exact ht.2⟩
    have hgk : g k = oneDelayStepFn τ₁ τ₂ w φ k k :=
      hg_agree k ⟨by linarith [hk0], le_rfl⟩
    have h_eq : g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
        ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1)) * Real.exp (-(1 / τ₁) * (t - s)) := by
      rw [hgt]
      dsimp only [oneDelayStepFn]
      simp only [ht_nle, ↓reduceIte, ← hgk]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1.le] at hs
      have hs1_mem : s - 1 ∈ Icc (-1 : ℝ) (k : ℝ) :=
        ⟨by linarith [hk0, hs.1], by linarith [hs.2, ht.2]⟩
      rw [← hg_agree k hs1_mem]
    have hmul := congrArg (· * Real.exp ((1 / τ₁) * (t - k))) h_eq
    rw [add_mul, mul_assoc (g k), ← Real.exp_add,
      show -(1 / τ₁) * (t - k) + (1 / τ₁) * (t - k) = 0 by ring, Real.exp_zero, mul_one,
      ← intervalIntegral.integral_mul_const] at hmul
    refine sub_eq_iff_eq_add'.mpr (hmul.trans (congrArg (g k + ·)
      (intervalIntegral.integral_congr fun s _ ↦ ?_)))
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hg_sol : IsOneDelayBanisterSol τ₁ τ₂ w g :=
    (isOneDelayBanisterSol_iff_step_integral hτ₁ hτ₂ hw hg_cont).mpr hg_step
  refine ⟨g, hg_init, hg_sol, fun h hh_init hh_sol t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have huniq : ∀ m : ℕ, EqOn h g (Icc (-1) (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro s hs
      rw [Nat.cast_zero] at hs
      exact (hh_init hs).trans (hg_init hs).symm
    | succ m ih =>
      intro s hs
      by_cases hsm : s ≤ (m : ℝ)
      · exact ih ⟨hs.1, hsm⟩
      · have hs_mem : s ∈ Ioc (m : ℝ) ((m : ℝ) + 1) :=
          ⟨not_le.mp hsm, by push_cast at hs; exact hs.2⟩
        have hh_eq := oneDelayBanister_step_eq_of_isOneDelayBanisterSol hw hh_sol hs_mem
        have hg_eq := oneDelayBanister_step_eq_of_isOneDelayBanisterSol hw hg_sol hs_mem
        have hm0 : (-1 : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [hh_eq, hg_eq, ih ⟨hm0, le_rfl⟩]
        congr 1
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs_mem.1.le] at hu
        have hu_mem : u - 1 ∈ Icc (-1 : ℝ) (m : ℝ) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) m, hu.1], by linarith [hu.2, hs_mem.2]⟩
        rw [ih hu_mem]
  exact huniq k ⟨ht, hk⟩

end MethodOfSteps

section OneDelayDiscrete

/-- Right-hand side of one step of the discrete one-delay Banister recurrence (for
$\tau_1, \tau_2 \neq 0$):
$$(w(k) + g(k) - \frac{1}{\tau_2} g(k - 1)) e^{-\frac{1}{\tau_1}}.$$ -/
noncomputable def oneDelayDiscreteStep (τ₁ τ₂ : ℝ) (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0)
    (w g : ℤ → ℝ) (k : ℤ) : ℝ :=
  (w k + g k - (1 / τ₂) * g (k - 1)) * Real.exp (-(1 / τ₁))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.oneDelayDiscreteStep`. -/
lemma oneDelayDiscreteStep_def (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w g : ℤ → ℝ)
    (k : ℤ) :
    oneDelayDiscreteStep τ₁ τ₂ hτ₁ hτ₂ w g k =
      (w k + g k - (1 / τ₂) * g (k - 1)) * Real.exp (-(1 / τ₁)) := rfl

/-- Algebraic equivalence of the two forms of the discrete one-delay step. -/
theorem oneDelayDiscrete_rec_step_eq (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w g : ℤ → ℝ)
    (k : ℤ) :
    g k * Real.exp (-(1 / τ₁)) + (w k - (1 / τ₂) * g (k - 1)) * Real.exp (-(1 / τ₁)) =
      oneDelayDiscreteStep τ₁ τ₂ hτ₁ hτ₂ w g k := by
  dsimp only [oneDelayDiscreteStep]
  ring

/-- Explicit sequence `ℤ → ℝ` generated by the discrete one-delay recurrence (for
$\tau_1, \tau_2 \neq 0$) from initial values `g(-1) = gNeg1` and `g(0) = g0` (vanishing for
`k < -1`). -/
noncomputable def oneDelayDiscrete (τ₁ τ₂ : ℝ) (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0) (w : ℤ → ℝ)
    (gNeg1 g0 : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then
    (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (gNeg1, g0)
      (fun m p ↦ (p.2, (w m + p.2 - (1 / τ₂) * p.1) * Real.exp (-(1 / τ₁)))) k.toNat).2
  else if k = -1 then gNeg1 else 0

/-- Definitional unfolding of `Papers.arxiv_1612_08591.oneDelayDiscrete`. -/
lemma oneDelayDiscrete_def (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w : ℤ → ℝ)
    (gNeg1 g0 : ℝ) (k : ℤ) :
    oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 k =
      if 0 ≤ k then
        (Nat.rec (motive := fun _ ↦ ℝ × ℝ) (gNeg1, g0)
          (fun m p ↦ (p.2, (w m + p.2 - (1 / τ₂) * p.1) * Real.exp (-(1 / τ₁)))) k.toNat).2
      else if k = -1 then gNeg1 else 0 := rfl

@[simp, grind =]
lemma oneDelayDiscrete_zero (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w : ℤ → ℝ)
    (gNeg1 g0 : ℝ) :
    oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 0 = g0 := by
  simp [oneDelayDiscrete]

@[simp, grind =]
lemma oneDelayDiscrete_neg_one (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w : ℤ → ℝ)
    (gNeg1 g0 : ℝ) :
    oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 (-1) = gNeg1 := by
  simp [oneDelayDiscrete]

/-- When initial values `g(-1)` and `g(0)` are `0`, `Papers.arxiv_1612_08591.oneDelayDiscrete`
vanishes at all `k ≤ 0`. -/
@[simp, grind =]
lemma oneDelayDiscrete_of_nonpos (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w : ℤ → ℝ)
    {k : ℤ} (hk : k ≤ 0) :
    oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w 0 0 k = 0 := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp [oneDelayDiscrete]
  · simp [oneDelayDiscrete, not_le.mpr hlt]

/-- Every `k ≥ 0` step of `Papers.arxiv_1612_08591.oneDelayDiscrete` satisfies the discrete
one-delay recurrence. -/
theorem oneDelayDiscrete_eq_step (τ₁ τ₂ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (w : ℤ → ℝ)
    (gNeg1 g0 : ℝ) (k : ℕ) :
    oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 ((k : ℤ) + 1) =
      oneDelayDiscreteStep τ₁ τ₂ hτ₁ hτ₂ w (oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0) k := by
  let pair : ℕ → ℝ × ℝ := Nat.rec (gNeg1, g0)
    fun m p ↦ (p.2, (w m + p.2 - (1 / τ₂) * p.1) * Real.exp (-(1 / τ₁)))
  have hfst : ∀ m : ℕ,
      (pair m).1 = oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 ((m : ℤ) - 1) := by
    intro m
    cases m with
    | zero => simp [pair, oneDelayDiscrete]
    | succ m =>
      have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      have htoNat : (m : ℤ).toNat = m := by omega
      simp [pair, oneDelayDiscrete, hm0, htoNat]
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hto1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have hto0 : (k : ℤ).toNat = k := by omega
  change (pair ((k : ℤ) + 1).toNat).2 =
    (w k + oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 k -
      (1 / τ₂) * oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 ((k : ℤ) - 1)) * Real.exp (-(1 / τ₁))
  rw [hto1]
  have hg_k : oneDelayDiscrete τ₁ τ₂ hτ₁ hτ₂ w gNeg1 g0 k = (pair k).2 := by
    simp [oneDelayDiscrete, hk0, hto0, pair]
  rw [hg_k, ← hfst k]

/-- **Recurrence-to-sum equivalence**: for $\tau_1, \tau_2 \neq 0$ and any sequence `g : ℤ → ℝ`
with `g 0 = 0`, `g` satisfies the discrete one-delay recurrence for all $k \in \mathbb{N}$ iff
$$g(n) = \sum_{i = 0}^{n - 1} \left[w(i) - \frac{1}{\tau_2} g(i - 1)\right]
e^{-\frac{1}{\tau_1}(n - i)}$$
for all $n \in \mathbb{N}$. -/
theorem oneDelayDiscrete_iff_sum {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) {w g : ℤ → ℝ}
    (hg0 : g 0 = 0) :
    (∀ k : ℕ, g ((k : ℤ) + 1) = oneDelayDiscreteStep τ₁ τ₂ hτ₁ hτ₂ w g k) ↔
      ∀ n : ℕ, g n = ∑ i ∈ Finset.Ico (0 : ℤ) n,
        (w i - (1 / τ₂) * g (i - 1)) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
  have hIco_last : ∀ m : ℕ, Finset.Ico (m : ℤ) ((m : ℤ) + 1) = {(m : ℤ)} := fun m ↦ by
    ext j; simp; omega
  constructor
  · intro hrec n
    induction n with
    | zero => simp [hg0]
    | succ n ih =>
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [hsucc, hrec n, sum_Ico_split_int hn0 (by omega : (n : ℤ) ≤ (n : ℤ) + 1),
        hIco_last n, Finset.sum_singleton,
        sum_Ico_shift_exp (1 / τ₁) n (fun i ↦ w i - (1 / τ₂) * g (i - 1)), ← ih]
      rw [show ((n + 1 : ℕ) : ℝ) - ((n : ℤ) : ℝ) = 1 by push_cast; ring, mul_one]
      exact (oneDelayDiscrete_rec_step_eq τ₁ τ₂ hτ₁ hτ₂ w g n).symm
  · intro hsum k
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hsucc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    have hk_next := hsum (k + 1)
    rw [hsucc, sum_Ico_split_int hk0 (by omega : (k : ℤ) ≤ (k : ℤ) + 1),
      hIco_last k, Finset.sum_singleton,
      sum_Ico_shift_exp (1 / τ₁) k (fun i ↦ w i - (1 / τ₂) * g (i - 1)), ← hsum k] at hk_next
    rw [hk_next, show ((k + 1 : ℕ) : ℝ) - ((k : ℤ) : ℝ) = 1 by push_cast; ring, mul_one]
    exact oneDelayDiscrete_rec_step_eq τ₁ τ₂ hτ₁ hτ₂ w g k

/-- **Reduced discrete convolution sum**: when $\tau_1, \tau_2 \neq 0$, $w(0) = 0$, $g(-1) = 0$,
and $g(0) = 0$, any sequence satisfying the discrete one-delay recurrence satisfies
$$g(n) = \sum_{i = 1}^{n - 1} \left[w(i) - \frac{1}{\tau_2} g(i - 1)\right]
e^{-\frac{1}{\tau_1}(n - i)}$$
for all $n \in \mathbb{N}$. -/
theorem oneDelayDiscrete_eq_difer {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) {w g : ℤ → ℝ}
    (hw0 : w 0 = 0) (hg_neg1 : g (-1) = 0) (hg0 : g 0 = 0)
    (hrec : ∀ k : ℕ, g ((k : ℤ) + 1) = oneDelayDiscreteStep τ₁ τ₂ hτ₁ hτ₂ w g k) (n : ℕ) :
    g n = ∑ i ∈ Finset.Ico (1 : ℤ) n,
      (w i - (1 / τ₂) * g (i - 1)) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
  rw [(oneDelayDiscrete_iff_sum hτ₁ hτ₂ hg0).mp hrec n]
  cases n with
  | zero => simp
  | succ n =>
    have hn1 : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
    have h01 : Finset.Ico (0 : ℤ) 1 = {0} := by ext k; simp; omega
    rw [sum_Ico_split_int (zero_le_one : (0 : ℤ) ≤ 1) hn1, h01]
    simp [hw0, hg_neg1]

end OneDelayDiscrete

section Witnesses

/-- **Intended-domain non-vacuity witness** for the one-delay Banister model: with $\tau_1 = 2 > 0$,
$\tau_2 = 4 > 0$, continuous workload $w(t) = t$ satisfying $w(0) = 0$, and zero history on
$[-1, 0]$, there exists a unique continuous global solution $g$ which is strictly positive (hence
non-zero) at $t = 1$, and its discrete approximation satisfies the one-delay recurrence with
nontrivial values. -/
theorem exists_nontrivial_oneDelayBanisterSol_witness :
    ∃ g : ℝ → ℝ, EqOn g 0 (Icc (-1) 0) ∧
      IsOneDelayBanisterSol 2 4 (fun t ↦ t) g ∧ g 1 ≠ 0 ∧
      ∃ gd : ℤ → ℝ, gd (-1) = 0 ∧ gd 0 = 0 ∧
        (∀ k : ℕ, gd ((k : ℤ) + 1) =
          oneDelayDiscreteStep 2 4 (by norm_num) (by norm_num)
            (fun i : ℤ ↦ if i = 1 then 1 else 0) gd k) ∧
        gd 2 ≠ 0 := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  obtain ⟨g, hg_init, hg_sol, _⟩ := existsUnique_isOneDelayBanisterSol h2 h4
    continuousOn_id continuousOn_const
  have hg1_eq : g 1 = ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 2) * (1 - s)) :=
    (oneDelayBanister_eqOn_unit_interval continuousOn_id hg_sol hg_init
      ⟨zero_le_one, le_rfl⟩).2
  have hpos : 0 < g 1 := by
    rw [hg1_eq]
    have hcont : Continuous fun s : ℝ ↦ s * Real.exp (-(1 / 2) * (1 - s)) := by fun_prop
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun s hs ↦ mul_nonneg hs.1.le (Real.exp_nonneg _))
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  let wd : ℤ → ℝ := fun i ↦ if i = 1 then 1 else 0
  let gd := oneDelayDiscrete 2 4 h2 h4 wd 0 0
  refine ⟨g, hg_init, hg_sol, hpos.ne', gd, oneDelayDiscrete_neg_one 2 4 h2 h4 wd 0 0,
    oneDelayDiscrete_zero 2 4 h2 h4 wd 0 0, oneDelayDiscrete_eq_step 2 4 h2 h4 wd 0 0, ?_⟩
  have hgd1 : gd 1 = 0 := by
    simpa [gd, wd, oneDelayDiscreteStep] using oneDelayDiscrete_eq_step 2 4 h2 h4 wd 0 0 0
  have hgd2 : gd 2 = Real.exp (-(1 / 2)) := by
    simpa [gd, wd, oneDelayDiscreteStep, hgd1] using oneDelayDiscrete_eq_step 2 4 h2 h4 wd 0 0 1
  rw [hgd2]
  exact Real.exp_ne_zero _

end Witnesses

end Papers.arxiv_1612_08591
