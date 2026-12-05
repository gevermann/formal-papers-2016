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
# Three-Delay Banister Model

Formalization of Section 3.1 of Matabuena and Rodríguez-López (arXiv:1612.08591v1): the three-delay
differential equation Eq. (4), global and step-interval variation-of-constants equivalences,
method-of-steps global well-posedness on `[-3, \infty)`, bridge to
`PaperLib.ODE.IsGlobalRetardedSol 3`, the complete discrete algebraic regrouping chain
(lines 246–276), and the discrete recurrence Eq. (5).

## Main declarations

* Three-delay DDE Eq. (4): `Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`,
  `Papers.arxiv_1612_08591.isThreeDelayBanisterSol_iff`,
  `Papers.arxiv_1612_08591.isThreeDelayBanisterSol_iff_global_integral`,
  `Papers.arxiv_1612_08591.threeDelayBanister_eq_global_integral_of_zero`,
  `Papers.arxiv_1612_08591.isThreeDelayBanisterSol_iff_step_integral`,
  `Papers.arxiv_1612_08591.threeDelayBanister_step_eq_of_isThreeDelayBanisterSol`.
* Global well-posedness and `RetardedEquation` bridge:
  `Papers.arxiv_1612_08591.threeDelayBanisterField`,
  `Papers.arxiv_1612_08591.existsUnique_isThreeDelayBanisterSol`,
  `Papers.arxiv_1612_08591.isRetardedLipschitz_threeDelayBanisterField`,
  `Papers.arxiv_1612_08591.isThreeDelayBanisterSol_const_iff_isGlobalRetardedSol`.
* Discrete recurrence Eq. (5) and algebraic regrouping chain:
  `Papers.arxiv_1612_08591.threeDelayDiscreteStep`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_eq_step`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_rec_step_eq`,
  `Papers.arxiv_1612_08591.threeDelayDiscreteSum`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_iff_sum`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line247`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line252`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line256`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line260`,
  `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line268`.
* Intended-domain witness:
  `Papers.arxiv_1612_08591.exists_nontrivial_threeDelayBanisterSol_witness`.

## Source correspondence

* Section 3.1 (lines 223–295) of `Banister_AMC.tex` (`arXiv:1612.08591v1`):
  - Eq. (4) (line 226): `Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`.
  - Lines 229–236: `Papers.arxiv_1612_08591.isThreeDelayBanisterSol_iff_global_integral`,
    `Papers.arxiv_1612_08591.threeDelayBanister_eq_global_integral_of_zero`.
  - Lines 238–277: `Papers.arxiv_1612_08591.threeDelayDiscreteSum`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_iff_sum`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line247`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line252`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line256`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line260`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_sum_eq_line268`.
  - Lines 280–282: `Papers.arxiv_1612_08591.isThreeDelayBanisterSol_iff_step_integral`,
    `Papers.arxiv_1612_08591.threeDelayBanister_step_eq_of_isThreeDelayBanisterSol`.
  - Eq. (5) (lines 284–294): `Papers.arxiv_1612_08591.threeDelayDiscreteStep`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_rec_step_eq`,
    `Papers.arxiv_1612_08591.threeDelayDiscrete_eq_step`.
-/

@[expose] public section

open Filter MeasureTheory ODE Real Set
open scoped Topology

namespace Papers.arxiv_1612_08591

section ThreeDelayODE

/-- A function $g \colon \mathbb{R} \to \mathbb{R}$ solves the three-delay Banister delay
differential equation
$$g'(t) = -\frac{1}{\tau_1} g(t) - \frac{1}{\tau_2} g(t - 1) - \frac{1}{\tau_3} g(t - 2)
- \frac{1}{\tau_4} g(t - 3) + w(t)$$
on $[0, \infty)$ when $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$, $g$ is continuous on
$[-3, \infty)$, and $g$ satisfies the derivative equation within $[0, \infty)$ at every
$t \ge 0$. -/
def IsThreeDelayBanisterSol (τ₁ τ₂ τ₃ τ₄ : ℝ) (w g : ℝ → ℝ) : Prop :=
  τ₁ ≠ 0 ∧ τ₂ ≠ 0 ∧ τ₃ ≠ 0 ∧ τ₄ ≠ 0 ∧ ContinuousOn g (Ici (-3)) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt g
      (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
        (1 / τ₄) * g (t - 3) + w t) (Ici 0) t

/-- Definitional unfolding of `Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`. -/
lemma isThreeDelayBanisterSol_def (τ₁ τ₂ τ₃ τ₄ : ℝ) (w g : ℝ → ℝ) :
    IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g =
      (τ₁ ≠ 0 ∧ τ₂ ≠ 0 ∧ τ₃ ≠ 0 ∧ τ₄ ≠ 0 ∧ ContinuousOn g (Ici (-3)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt g
          (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
            (1 / τ₄) * g (t - 3) + w t) (Ici 0) t) := rfl

/-- Equivalent characterization of `Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`. -/
@[simp, grind =]
lemma isThreeDelayBanisterSol_iff (τ₁ τ₂ τ₃ τ₄ : ℝ) (w g : ℝ → ℝ) :
    IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g ↔
      τ₁ ≠ 0 ∧ τ₂ ≠ 0 ∧ τ₃ ≠ 0 ∧ τ₄ ≠ 0 ∧ ContinuousOn g (Ici (-3)) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt g
          (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
            (1 / τ₄) * g (t - 3) + w t) (Ici 0) t := Iff.rfl

/-- First nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`. -/
lemma IsThreeDelayBanisterSol.tau₁_ne_zero {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) : τ₁ ≠ 0 := hg.1

/-- Second nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`. -/
lemma IsThreeDelayBanisterSol.tau₂_ne_zero {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) : τ₂ ≠ 0 := hg.2.1

/-- Third nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`. -/
lemma IsThreeDelayBanisterSol.tau₃_ne_zero {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) : τ₃ ≠ 0 := hg.2.2.1

/-- Fourth nonzero time-constant witness extracted from
`Papers.arxiv_1612_08591.IsThreeDelayBanisterSol`. -/
lemma IsThreeDelayBanisterSol.tau₄_ne_zero {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) : τ₄ ≠ 0 := hg.2.2.2.1

/-- Continuity on $[-3, \infty)$ of a three-delay Banister solution. -/
lemma IsThreeDelayBanisterSol.continuousOn {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) : ContinuousOn g (Ici (-3)) := hg.2.2.2.2.1

/-- Forward derivative within $[0, \infty)$ of a three-delay Banister solution. -/
lemma IsThreeDelayBanisterSol.hasDerivWithinAt {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) :
    ∀ t ∈ Ici 0, HasDerivWithinAt g
      (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
        (1 / τ₄) * g (t - 3) + w t) (Ici 0) t := hg.2.2.2.2.2

/-- Two-sided derivative of a three-delay Banister solution at every $t > 0$. -/
theorem IsThreeDelayBanisterSol.hasDerivAt {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hg : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt g
      (-(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
        (1 / τ₄) * g (t - 3) + w t) t :=
  (hg.hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma continuousOn_threeDelay_forcing {τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici (-3))) :
    ContinuousOn (fun s ↦ w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
      (1 / τ₄) * g (s - 3)) (Ici 0) := by
  have h1 : ContinuousOn (fun s ↦ g (s - 1)) (Ici 0) :=
    hg.comp (Continuous.continuousOn (by fun_prop))
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith
  have h2 : ContinuousOn (fun s ↦ g (s - 2)) (Ici 0) :=
    hg.comp (Continuous.continuousOn (by fun_prop))
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith
  have h3 : ContinuousOn (fun s ↦ g (s - 3)) (Ici 0) :=
    hg.comp (Continuous.continuousOn (by fun_prop))
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith
  exact ((hw.sub (continuousOn_const.mul h1)).sub (continuousOn_const.mul h2)).sub
    (continuousOn_const.mul h3)

private lemma threeDelay_rhs_eq {τ₁ τ₂ τ₃ τ₄ : ℝ} (w g : ℝ → ℝ) (t : ℝ) :
    -(1 / τ₁) * g t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
      (1 / τ₄) * g (t - 3) + w t =
      -(1 / τ₁) * g t + (w t - (1 / τ₂) * g (t - 1) - (1 / τ₃) * g (t - 2) -
        (1 / τ₄) * g (t - 3)) := by ring

/-- Autonomous retarded vector field on history segments for the three-delay Banister equation
with $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$ and constant training load $w_0$. -/
noncomputable def threeDelayBanisterField (τ₁ τ₂ τ₃ τ₄ : ℝ) (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0)
    (_hτ₃ : τ₃ ≠ 0) (_hτ₄ : τ₄ ≠ 0) (w₀ : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  -(1 / τ₁) * ψ 0 - (1 / τ₂) * ψ (-1) - (1 / τ₃) * ψ (-2) - (1 / τ₄) * ψ (-3) + w₀

/-- Definitional unfolding of `Papers.arxiv_1612_08591.threeDelayBanisterField`. -/
lemma threeDelayBanisterField_def (τ₁ τ₂ τ₃ τ₄ : ℝ) (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0)
    (hτ₄ : τ₄ ≠ 0) (w₀ : ℝ) (ψ : ℝ → ℝ) :
    threeDelayBanisterField τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w₀ ψ =
      -(1 / τ₁) * ψ 0 - (1 / τ₂) * ψ (-1) - (1 / τ₃) * ψ (-2) - (1 / τ₄) * ψ (-3) + w₀ := rfl

/-- **Retarded Lipschitz property for the autonomous three-delay Banister field**: when $\tau_1,
\tau_2, \tau_3, \tau_4 \neq 0$ and $w$ is a constant $w_0$, the history functional $\psi \mapsto
-\frac{1}{\tau_1} \psi(0) - \frac{1}{\tau_2} \psi(-1) - \frac{1}{\tau_3} \psi(-2) -
\frac{1}{\tau_4} \psi(-3) + w_0$ is Lipschitz on $C([-3, 0], \mathbb{R})$ with constant
$|\tau_1^{-1}| + |\tau_2^{-1}| + |\tau_3^{-1}| + |\tau_4^{-1}|$. -/
theorem isRetardedLipschitz_threeDelayBanisterField {τ₁ τ₂ τ₃ τ₄ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w₀ : ℝ) :
    IsRetardedLipschitz (threeDelayBanisterField τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w₀) 3
      (|1 / τ₁| + |1 / τ₂| + |1 / τ₃| + |1 / τ₄|) := by
  refine ⟨by positivity, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  have hsub_cont : ContinuousOn (φ₁ - φ₂) (Icc (-3 : ℝ) 0) := h₁.sub h₂
  have hb : ∀ θ ∈ Icc (-3 : ℝ) 0, |φ₁ θ - φ₂ θ| ≤ historySupNorm 3 (φ₁ - φ₂) := fun θ hθ ↦ by
    simpa [Real.norm_eq_abs] using norm_apply_le_historySupNorm hsub_cont hθ
  have h0 := hb 0 ⟨by norm_num, le_rfl⟩
  have hneg1 := hb (-1) ⟨by norm_num, by norm_num⟩
  have hneg2 := hb (-2) ⟨by norm_num, by norm_num⟩
  have hneg3 := hb (-3) ⟨le_rfl, by norm_num⟩
  have hdiff : threeDelayBanisterField τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w₀ φ₁ -
      threeDelayBanisterField τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w₀ φ₂ =
      (-(1 / τ₁)) * (φ₁ 0 - φ₂ 0) + (-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1)) +
      (-(1 / τ₃)) * (φ₁ (-2) - φ₂ (-2)) + (-(1 / τ₄)) * (φ₁ (-3) - φ₂ (-3)) := by
    dsimp only [threeDelayBanisterField]
    ring
  rw [Real.norm_eq_abs, hdiff]
  calc |(-(1 / τ₁)) * (φ₁ 0 - φ₂ 0) + (-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1)) +
        (-(1 / τ₃)) * (φ₁ (-2) - φ₂ (-2)) + (-(1 / τ₄)) * (φ₁ (-3) - φ₂ (-3))|
      ≤ |(-(1 / τ₁)) * (φ₁ 0 - φ₂ 0) + (-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1)) +
          (-(1 / τ₃)) * (φ₁ (-2) - φ₂ (-2))| +
          |(-(1 / τ₄)) * (φ₁ (-3) - φ₂ (-3))| := abs_add_le _ _
    _ ≤ (|(-(1 / τ₁)) * (φ₁ 0 - φ₂ 0) + (-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1))| +
          |(-(1 / τ₃)) * (φ₁ (-2) - φ₂ (-2))|) +
          |(-(1 / τ₄)) * (φ₁ (-3) - φ₂ (-3))| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|(-(1 / τ₁)) * (φ₁ 0 - φ₂ 0)| + |(-(1 / τ₂)) * (φ₁ (-1) - φ₂ (-1))|) +
          |(-(1 / τ₃)) * (φ₁ (-2) - φ₂ (-2))|) +
          |(-(1 / τ₄)) * (φ₁ (-3) - φ₂ (-3))| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ = |1 / τ₁| * |φ₁ 0 - φ₂ 0| + |1 / τ₂| * |φ₁ (-1) - φ₂ (-1)| +
          |1 / τ₃| * |φ₁ (-2) - φ₂ (-2)| + |1 / τ₄| * |φ₁ (-3) - φ₂ (-3)| := by
        simp [abs_mul, abs_neg]
    _ ≤ |1 / τ₁| * historySupNorm 3 (φ₁ - φ₂) + |1 / τ₂| * historySupNorm 3 (φ₁ - φ₂) +
          |1 / τ₃| * historySupNorm 3 (φ₁ - φ₂) + |1 / τ₄| * historySupNorm 3 (φ₁ - φ₂) := by
        gcongr
    _ = (|1 / τ₁| + |1 / τ₂| + |1 / τ₃| + |1 / τ₄|) * historySupNorm 3 (φ₁ - φ₂) := by ring

/-- **Bridge to `PaperLib.ODE.IsGlobalRetardedSol`**: for $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$
and constant training load $w(t) = w_0$, a curve $g$ solves the three-delay Banister equation from
initial history $\varphi$ on $[-3, 0]$ iff it is a global retarded solution in the sense of
`PaperLib.ODE.IsGlobalRetardedSol`. -/
theorem isThreeDelayBanisterSol_const_iff_isGlobalRetardedSol {τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w₀ : ℝ) (φ g : ℝ → ℝ) :
    (IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ (fun _ ↦ w₀) g ∧ EqOn g φ (Icc (-3) 0)) ↔
      IsGlobalRetardedSol 3 (threeDelayBanisterField τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w₀) φ g := by
  simp only [isThreeDelayBanisterSol_iff, isGlobalRetardedSol_iff, threeDelayBanisterField_def,
    historySegment_apply, add_zero, ← sub_eq_add_neg]
  exact ⟨fun ⟨⟨_, _, _, _, hcont, hderiv⟩, hinit⟩ ↦ ⟨hinit, hcont, hderiv⟩,
    fun ⟨hinit, hcont, hderiv⟩ ↦ ⟨⟨hτ₁, hτ₂, hτ₃, hτ₄, hcont, hderiv⟩, hinit⟩⟩

/-- **Global variation-of-constants equivalence for the three-delay Banister equation**: for
$\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$, $w$ continuous on $[0, \infty)$, and $g$ continuous on
$[-3, \infty)$, $g$ solves the three-delay Banister equation iff
$$g(t) = g(0) e^{-\frac{1}{\tau_1} t} + \int_0^t \left[w(s) - \frac{1}{\tau_2} g(s - 1) -
\frac{1}{\tau_3} g(s - 2) - \frac{1}{\tau_4} g(s - 3)\right] e^{-\frac{1}{\tau_1}(t - s)}
\,\mathrm{d}s \quad (t \ge 0).$$ -/
theorem isThreeDelayBanisterSol_iff_global_integral {τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici (-3))) :
    IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g ↔
      ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
        ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
          (1 / τ₄) * g (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) := by
  have hF := continuousOn_threeDelay_forcing (τ₂ := τ₂) (τ₃ := τ₃) (τ₄ := τ₄) hw hg
  have hg0 : ContinuousOn g (Ici 0) := hg.mono (Ici_subset_Ici.mpr (by norm_num))
  constructor
  · intro hsol t ht
    have hsub := intervalIntegral_damped_sub_eq ht le_rfl
      (hF.mono Icc_subset_Ici_self) (hg0.mono Icc_subset_Ici_self) fun s hs ↦ by
        simpa only [threeDelay_rhs_eq] using hsol.hasDerivWithinAt s hs
    simpa using intervalIntegral_damped_eq_of_sub hsub
  · intro hint
    refine ⟨hτ₁, hτ₂, hτ₃, hτ₄, hg, fun t ht ↦ ?_⟩
    simpa only [threeDelay_rhs_eq] using hasDerivWithinAt_of_global_damped_integral hF hint ht

/-- Global integral representation of a three-delay Banister solution when $g(0) = 0$. -/
theorem threeDelayBanister_eq_global_integral_of_zero {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hsol : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g)
    (hg0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    g t = ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
      (1 / τ₄) * g (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) := by
  rw [(isThreeDelayBanisterSol_iff_global_integral hsol.tau₁_ne_zero hsol.tau₂_ne_zero
    hsol.tau₃_ne_zero hsol.tau₄_ne_zero hw hsol.continuousOn).mp hsol t ht,
    hg0, zero_mul, zero_add]

/-- **Step-interval integral equivalence for the three-delay Banister equation**: for $\tau_1,
\tau_2, \tau_3, \tau_4 \neq 0$, $w$ continuous on $[0, \infty)$, and $g$ continuous on
$[-3, \infty)$, $g$ solves the three-delay Banister equation iff for every $k \in \mathbb{N}$ and
$t \in (k, k + 1]$,
$$g(t) = g(k) e^{-\frac{1}{\tau_1}(t - k)} + \int_k^t \left[w(s) - \frac{1}{\tau_2} g(s - 1) -
\frac{1}{\tau_3} g(s - 2) - \frac{1}{\tau_4} g(s - 3)\right] e^{-\frac{1}{\tau_1}(t - s)}
\,\mathrm{d}s.$$ -/
theorem isThreeDelayBanisterSol_iff_step_integral {τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hg : ContinuousOn g (Ici (-3))) :
    IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g ↔
      ∀ k : ℕ, ∀ t ∈ Ioc (k : ℝ) ((k : ℝ) + 1),
        g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
          ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
            (1 / τ₄) * g (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) := by
  have hF := continuousOn_threeDelay_forcing (τ₂ := τ₂) (τ₃ := τ₃) (τ₄ := τ₄) hw hg
  constructor
  · intro hsol k t ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsub : Icc (k : ℝ) t ⊆ Ici 0 := fun s hs ↦ hk0.trans hs.1
    have hg_Icc : ContinuousOn g (Icc (k : ℝ) t) :=
      hg.mono (hsub.trans (Ici_subset_Ici.mpr (by norm_num)))
    have hd := intervalIntegral_damped_sub_eq ht.1.le hk0 (hF.mono hsub) hg_Icc fun s hs ↦ by
      simpa only [threeDelay_rhs_eq] using hsol.hasDerivWithinAt s hs
    exact intervalIntegral_damped_eq_of_sub hd
  · intro hstep
    have hstep_Icc : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * t) - g k * Real.exp ((1 / τ₁) * k) =
          ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
            (1 / τ₄) * g (s - 3)) * Real.exp ((1 / τ₁) * s) := by
      intro k t ht
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp
      · have hmul := congrArg (· * Real.exp ((1 / τ₁) * t)) (hstep k t ⟨hlt, ht.2⟩)
        rw [add_mul, mul_assoc (g k), ← Real.exp_add,
          show -(1 / τ₁) * (t - k) + (1 / τ₁) * t = (1 / τ₁) * k by ring,
          ← intervalIntegral.integral_mul_const] at hmul
        refine sub_eq_iff_eq_add'.mpr (hmul.trans (congrArg (g k * Real.exp ((1 / τ₁) * k) + ·)
          (intervalIntegral.integral_congr fun s _ ↦ ?_)))
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    have hglobal_k : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        g t * Real.exp ((1 / τ₁) * t) = g 0 +
          ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
            (1 / τ₄) * g (s - 3)) * Real.exp ((1 / τ₁) * s) := by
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
        have hcomb : ContinuousOn (fun s ↦ (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
            (1 / τ₄) * g (s - 3)) * Real.exp ((1 / τ₁) * s)) (Ici 0) :=
          hF.mul (Continuous.continuousOn (by fun_prop))
        have hsub1 : uIcc (0 : ℝ) ((k : ℝ) + 1) ⊆ Ici 0 := by
          rw [uIcc_of_le (by linarith)]; exact Icc_subset_Ici_self
        have hsub2 : uIcc ((k : ℝ) + 1) t ⊆ Ici 0 := by
          rw [uIcc_of_le ht'.1]; exact fun s hs ↦ (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1).trans hs.1
        have hint1 : IntervalIntegrable (fun s ↦ (w s - (1 / τ₂) * g (s - 1) -
            (1 / τ₃) * g (s - 2) - (1 / τ₄) * g (s - 3)) * Real.exp ((1 / τ₁) * s))
            volume 0 ((k : ℝ) + 1) := (hcomb.mono hsub1).intervalIntegrable
        have hint2 : IntervalIntegrable (fun s ↦ (w s - (1 / τ₂) * g (s - 1) -
            (1 / τ₃) * g (s - 2) - (1 / τ₄) * g (s - 3)) * Real.exp ((1 / τ₁) * s))
            volume ((k : ℝ) + 1) t := (hcomb.mono hsub2).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        linarith
    have hint_all : ∀ t ≥ 0, g t = g 0 * Real.exp (-(1 / τ₁) * t) +
        ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
          (1 / τ₄) * g (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) := by
      intro t ht
      let k : ℕ := Nat.floor t
      have hk_mem : t ∈ Icc (k : ℝ) ((k : ℝ) + 1) :=
        ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
      have hsub := hglobal_k k t hk_mem
      have hsub' : g t * Real.exp ((1 / τ₁) * (t - 0)) - g 0 =
          ∫ s in (0 : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
            (1 / τ₄) * g (s - 3)) * Real.exp ((1 / τ₁) * (s - 0)) := by
        simpa using sub_eq_iff_eq_add'.mpr hsub
      simpa using intervalIntegral_damped_eq_of_sub hsub'
    exact (isThreeDelayBanisterSol_iff_global_integral hτ₁ hτ₂ hτ₃ hτ₄ hw hg).mpr hint_all

/-- Step-interval solution formula for a three-delay Banister solution. -/
theorem threeDelayBanister_step_eq_of_isThreeDelayBanisterSol {τ₁ τ₂ τ₃ τ₄ : ℝ} {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hsol : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ioc (k : ℝ) ((k : ℝ) + 1)) :
    g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
      ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
        (1 / τ₄) * g (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) :=
  (isThreeDelayBanisterSol_iff_step_integral hsol.tau₁_ne_zero hsol.tau₂_ne_zero
    hsol.tau₃_ne_zero hsol.tau₄_ne_zero hw hsol.continuousOn).mp hsol k t ht

end ThreeDelayODE

section MethodOfSteps

private noncomputable def threeDelayStepFn (τ₁ τ₂ τ₃ τ₄ : ℝ) (w φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => φ
  | k + 1 => fun t ↦ if t ≤ (k : ℝ) then threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k t else
      threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k k * Real.exp (-(1 / τ₁) * (t - k)) +
        ∫ s in (k : ℝ)..t,
          (w s - (1 / τ₂) * threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k (s - 1) -
            (1 / τ₃) * threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k (s - 2) -
            (1 / τ₄) * threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k (s - 3)) *
            Real.exp (-(1 / τ₁) * (t - s))

private lemma threeDelayStepFn_agree {τ₁ τ₂ τ₃ τ₄ : ℝ} {w φ : ℝ → ℝ} (k : ℕ) {t : ℝ}
    (ht : t ≤ (k : ℝ)) :
    threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ (k + 1) t = threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k t := by
  simp [threeDelayStepFn, ht]

private lemma threeDelayStepFn_continuousOn {τ₁ τ₂ τ₃ τ₄ : ℝ} {w φ : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hφ : ContinuousOn φ (Icc (-3) 0)) (k : ℕ) :
    ContinuousOn (threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k) (Icc (-3) (k : ℝ)) := by
  induction k with
  | zero => simpa [threeDelayStepFn] using hφ
  | succ k ih =>
    let prev := threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hdelay_cont : ContinuousOn (fun s ↦ (w s - (1 / τ₂) * prev (s - 1) -
        (1 / τ₃) * prev (s - 2) - (1 / τ₄) * prev (s - 3)) * Real.exp ((1 / τ₁) * s))
        (Icc (k : ℝ) ((k : ℝ) + 1)) := by
      have hw_Icc : ContinuousOn w (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        hw.mono fun s hs ↦ hk0.trans hs.1
      have hp1 : ContinuousOn (fun s ↦ prev (s - 1)) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        ih.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨by linarith [hs.1, hk0], by linarith [hs.2]⟩
      have hp2 : ContinuousOn (fun s ↦ prev (s - 2)) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        ih.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨by linarith [hs.1, hk0], by linarith [hs.2]⟩
      have hp3 : ContinuousOn (fun s ↦ prev (s - 3)) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        ih.comp (Continuous.continuousOn (by fun_prop))
          fun s hs ↦ ⟨by linarith [hs.1, hk0], by linarith [hs.2]⟩
      exact (((hw_Icc.sub (continuousOn_const.mul hp1)).sub
        (continuousOn_const.mul hp2)).sub (continuousOn_const.mul hp3)).mul
        (Continuous.continuousOn (by fun_prop))
    have hint_on : IntegrableOn (fun s ↦ (w s - (1 / τ₂) * prev (s - 1) -
        (1 / τ₃) * prev (s - 2) - (1 / τ₄) * prev (s - 3)) * Real.exp ((1 / τ₁) * s))
        (uIcc (k : ℝ) ((k : ℝ) + 1)) volume := by
      rw [uIcc_of_le hk_le]; exact hdelay_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun t ↦ ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * prev (s - 1) -
        (1 / τ₃) * prev (s - 2) - (1 / τ₄) * prev (s - 3)) * Real.exp ((1 / τ₁) * s))
        (Icc (k : ℝ) ((k : ℝ) + 1)) := by
      have hp0 := intervalIntegral.continuousOn_primitive_interval hint_on
      rwa [uIcc_of_le hk_le] at hp0
    let rhs : ℝ → ℝ := fun t ↦ Real.exp (-(1 / τ₁) * t) * (prev k * Real.exp ((1 / τ₁) * k) +
      ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * prev (s - 1) - (1 / τ₃) * prev (s - 2) -
        (1 / τ₄) * prev (s - 3)) * Real.exp ((1 / τ₁) * s))
    have hrhs_cont : ContinuousOn rhs (Icc (k : ℝ) ((k : ℝ) + 1)) :=
      (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add hprim)
    have hrhs_eq : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        rhs t = prev k * Real.exp (-(1 / τ₁) * (t - k)) + ∫ s in (k : ℝ)..t,
          (w s - (1 / τ₂) * prev (s - 1) - (1 / τ₃) * prev (s - 2) -
            (1 / τ₄) * prev (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) := by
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
    have hright : ContinuousOn (threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ (k + 1))
        (Icc (k : ℝ) ((k : ℝ) + 1)) := hrhs_cont.congr fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp [threeDelayStepFn, prev, hrhs_eq _ ht]
      · have hnot : ¬ t ≤ (k : ℝ) := not_le.mpr hlt
        simp [threeDelayStepFn, prev, hnot, hrhs_eq t ht]
    have hleft : ContinuousOn (threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ (k + 1))
        (Icc (-3) (k : ℝ)) := ih.congr fun t ht ↦ by simp [threeDelayStepFn, ht.2]
    have hpush : (Icc (-3) (k : ℝ) ∪ Icc (k : ℝ) ((k : ℝ) + 1)) =
        Icc (-3) (((k + 1 : ℕ) : ℝ)) := by
      push_cast
      exact Icc_union_Icc_eq_Icc (by linarith [hk0]) hk_le
    rw [← hpush]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

private lemma threeDelayStepFn_mono {τ₁ τ₂ τ₃ τ₄ : ℝ} {w φ : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : t ≤ (m : ℝ)) :
    threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ n t = threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ m t := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases hmn.eq_or_lt with rfl | hlt
    · rfl
    · have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      rw [threeDelayStepFn_agree n (ht.trans hm_le), ih (Nat.lt_succ_iff.mp hlt)]

/-- **Global existence and uniqueness for the three-delay Banister model** via the method of
steps: for $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$, $w$ continuous on $[0, \infty)$, and $\varphi$
continuous on $[-3, 0]$, there exists a unique continuous solution $g$ on $[-3, \infty)$ agreeing
with $\varphi$ on $[-3, 0]$ and solving the three-delay Banister equation on $[0, \infty)$. -/
theorem existsUnique_isThreeDelayBanisterSol {τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {w φ : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hφ : ContinuousOn φ (Icc (-3) 0)) :
    ∃ g : ℝ → ℝ, EqOn g φ (Icc (-3) 0) ∧ IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g ∧
      ∀ h : ℝ → ℝ, EqOn h φ (Icc (-3) 0) → IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w h →
        EqOn h g (Ici (-3)) := by
  let g : ℝ → ℝ := fun t ↦
    if t ≤ 0 then φ t else threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ (Nat.floor t + 1) t
  have hg_init : EqOn g φ (Icc (-3) 0) := fun t ht ↦ by simp [g, ht.2]
  have hg_agree :
      ∀ m : ℕ, EqOn g (threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ m) (Icc (-3) (m : ℝ)) := by
    intro m t ht
    by_cases ht0 : t ≤ 0
    · simp only [g, ht0, ↓reduceIte]
      exact (threeDelayStepFn_mono (Nat.zero_le m) (Nat.cast_zero (R := ℝ).symm ▸ ht0)).symm
    · simp only [g, ht0, ↓reduceIte]
      have hlt_floor : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      rcases le_or_gt (Nat.floor t + 1) m with hkm | hmk
      · exact (threeDelayStepFn_mono hkm (by exact_mod_cast hlt_floor.le)).symm
      · exact threeDelayStepFn_mono hmk.le ht.2
  have hg_cont : ContinuousOn g (Ici (-3)) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    have hcont_m := (threeDelayStepFn_continuousOn (τ₁ := τ₁) (τ₂ := τ₂) (τ₃ := τ₃)
      (τ₄ := τ₄) hw hφ m).congr fun s hs ↦ hg_agree m hs
    exact (hcont_m t ⟨ht, hm.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt hm)
  have hg_step : ∀ k : ℕ, ∀ t ∈ Ioc (k : ℝ) ((k : ℝ) + 1),
      g t = g k * Real.exp (-(1 / τ₁) * (t - k)) +
        ∫ s in (k : ℝ)..t, (w s - (1 / τ₂) * g (s - 1) - (1 / τ₃) * g (s - 2) -
          (1 / τ₄) * g (s - 3)) * Real.exp (-(1 / τ₁) * (t - s)) := by
    intro k t ht
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht_nle : ¬ t ≤ (k : ℝ) := not_le.mpr ht.1
    have hgt : g t = threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ (k + 1) t :=
      hg_agree (k + 1) ⟨by linarith [hk0, ht.1], by push_cast; exact ht.2⟩
    have hgk : g k = threeDelayStepFn τ₁ τ₂ τ₃ τ₄ w φ k k :=
      hg_agree k ⟨by linarith [hk0], le_rfl⟩
    rw [hgt]
    dsimp only [threeDelayStepFn]
    simp only [ht_nle, ↓reduceIte, ← hgk]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1.le] at hs
    have hs1 : s - 1 ∈ Icc (-3 : ℝ) (k : ℝ) := ⟨by linarith [hk0, hs.1], by linarith [hs.2, ht.2]⟩
    have hs2 : s - 2 ∈ Icc (-3 : ℝ) (k : ℝ) := ⟨by linarith [hk0, hs.1], by linarith [hs.2, ht.2]⟩
    have hs3 : s - 3 ∈ Icc (-3 : ℝ) (k : ℝ) := ⟨by linarith [hk0, hs.1], by linarith [hs.2, ht.2]⟩
    rw [← hg_agree k hs1, ← hg_agree k hs2, ← hg_agree k hs3]
  have hg_sol : IsThreeDelayBanisterSol τ₁ τ₂ τ₃ τ₄ w g :=
    (isThreeDelayBanisterSol_iff_step_integral hτ₁ hτ₂ hτ₃ hτ₄ hw hg_cont).mpr hg_step
  refine ⟨g, hg_init, hg_sol, fun h hh_init hh_sol t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have huniq : ∀ m : ℕ, EqOn h g (Icc (-3) (m : ℝ)) := by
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
        have hh_eq := threeDelayBanister_step_eq_of_isThreeDelayBanisterSol hw hh_sol hs_mem
        have hg_eq := threeDelayBanister_step_eq_of_isThreeDelayBanisterSol hw hg_sol hs_mem
        have hm0 : (-3 : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        rw [hh_eq, hg_eq, ih ⟨hm0, le_rfl⟩]
        congr 1
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hs_mem.1.le] at hu
        have hu1 : u - 1 ∈ Icc (-3 : ℝ) (m : ℝ) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) m, hu.1], by linarith [hu.2, hs_mem.2]⟩
        have hu2 : u - 2 ∈ Icc (-3 : ℝ) (m : ℝ) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) m, hu.1], by linarith [hu.2, hs_mem.2]⟩
        have hu3 : u - 3 ∈ Icc (-3 : ℝ) (m : ℝ) :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) m, hu.1], by linarith [hu.2, hs_mem.2]⟩
        rw [ih hu1, ih hu2, ih hu3]
  exact huniq k ⟨ht, hk⟩

end MethodOfSteps

section ThreeDelayDiscrete

/-- Right-hand side of one step of the discrete three-delay recurrence (for $\tau_1, \tau_2,
\tau_3, \tau_4 \neq 0$):
$$\left[w(k) + g(k) - \frac{1}{\tau_2} g(k - 1) - \frac{1}{\tau_3} g(k - 2) -
\frac{1}{\tau_4} g(k - 3)\right] e^{-\frac{1}{\tau_1}}.$$ -/
noncomputable def threeDelayDiscreteStep (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0) (_hτ₃ : τ₃ ≠ 0) (_hτ₄ : τ₄ ≠ 0)
    (w g : ℤ → ℝ) (k : ℤ) : ℝ :=
  (w k + g k - (1 / τ₂) * g (k - 1) - (1 / τ₃) * g (k - 2) - (1 / τ₄) * g (k - 3)) *
    Real.exp (-(1 / τ₁))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.threeDelayDiscreteStep`. -/
lemma threeDelayDiscreteStep_def (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w g : ℤ → ℝ) (k : ℤ) :
    threeDelayDiscreteStep τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g k =
      (w k + g k - (1 / τ₂) * g (k - 1) - (1 / τ₃) * g (k - 2) - (1 / τ₄) * g (k - 3)) *
        Real.exp (-(1 / τ₁)) := rfl

/-- Algebraic equivalence of the two forms of the discrete three-delay step. -/
theorem threeDelayDiscrete_rec_step_eq (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w g : ℤ → ℝ) (k : ℤ) :
    g k * Real.exp (-(1 / τ₁)) +
      (w k - (1 / τ₂) * g (k - 1) - (1 / τ₃) * g (k - 2) - (1 / τ₄) * g (k - 3)) *
        Real.exp (-(1 / τ₁)) =
      threeDelayDiscreteStep τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g k := by
  dsimp only [threeDelayDiscreteStep]
  ring

/-- Explicit sequence `ℤ → ℝ` generated by the discrete three-delay recurrence (for $\tau_1,
\tau_2, \tau_3, \tau_4 \neq 0$) from initial history `gInit` on `ℤ_{\le 0}`. -/
noncomputable def threeDelayDiscrete (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0) (_hτ₃ : τ₃ ≠ 0) (_hτ₄ : τ₄ ≠ 0)
    (w gInit : ℤ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then
    (Nat.rec (motive := fun _ ↦ ℝ × ℝ × ℝ × ℝ) (gInit (-3), gInit (-2), gInit (-1), gInit 0)
      (fun m q ↦ (q.2.1, q.2.2.1, q.2.2.2,
        (w m + q.2.2.2 - (1 / τ₂) * q.2.2.1 - (1 / τ₃) * q.2.1 - (1 / τ₄) * q.1) *
          Real.exp (-(1 / τ₁)))) k.toNat).2.2.2
  else gInit k

/-- Definitional unfolding of `Papers.arxiv_1612_08591.threeDelayDiscrete`. -/
lemma threeDelayDiscrete_def (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w gInit : ℤ → ℝ) (k : ℤ) :
    threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit k =
      if 0 ≤ k then
        (Nat.rec (motive := fun _ ↦ ℝ × ℝ × ℝ × ℝ) (gInit (-3), gInit (-2), gInit (-1), gInit 0)
          (fun m q ↦ (q.2.1, q.2.2.1, q.2.2.2,
            (w m + q.2.2.2 - (1 / τ₂) * q.2.2.1 - (1 / τ₃) * q.2.1 - (1 / τ₄) * q.1) *
              Real.exp (-(1 / τ₁)))) k.toNat).2.2.2
      else gInit k := rfl

@[simp, grind =]
lemma threeDelayDiscrete_of_nonpos (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w gInit : ℤ → ℝ) {k : ℤ}
    (hk : k ≤ 0) :
    threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit k = gInit k := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp [threeDelayDiscrete]
  · simp [threeDelayDiscrete, not_le.mpr hlt]

/-- Every `k ≥ 0` step of `Papers.arxiv_1612_08591.threeDelayDiscrete` satisfies the discrete
three-delay recurrence. -/
theorem threeDelayDiscrete_eq_step (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w gInit : ℤ → ℝ) (k : ℕ) :
    threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((k : ℤ) + 1) =
      threeDelayDiscreteStep τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w
        (threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit) k := by
  let step : ℕ → ℝ × ℝ × ℝ × ℝ :=
    Nat.rec (gInit (-3), gInit (-2), gInit (-1), gInit 0) fun m q ↦
      (q.2.1, q.2.2.1, q.2.2.2,
        (w m + q.2.2.2 - (1 / τ₂) * q.2.2.1 - (1 / τ₃) * q.2.1 - (1 / τ₄) * q.1) *
          Real.exp (-(1 / τ₁)))
  have hval : ∀ m : ℕ,
      (step m).2.2.2 = threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit (m : ℤ) ∧
      (step m).2.2.1 = threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((m : ℤ) - 1) ∧
      (step m).2.1 = threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((m : ℤ) - 2) ∧
      (step m).1 = threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((m : ℤ) - 3) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [step, threeDelayDiscrete]
      · simp [step, threeDelayDiscrete]
      · simp [step, threeDelayDiscrete]
      · simp [step, threeDelayDiscrete]
    | succ m ih =>
      have hms : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := Int.natCast_nonneg (m + 1)
      have hto1 : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := Int.toNat_natCast (m + 1)
      have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
      have hm3 : ((m + 1 : ℕ) : ℤ) - 3 = (m : ℤ) - 2 := by omega
      refine ⟨?_, hm1 ▸ ih.1, hm2 ▸ ih.2.1, hm3 ▸ ih.2.2.1⟩
      dsimp only [threeDelayDiscrete]
      simp only [hms, ↓reduceIte, hto1]
      rfl
  have hto1 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  change (step ((k : ℤ) + 1).toNat).2.2.2 =
    (w k + threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit k -
      (1 / τ₂) * threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((k : ℤ) - 1) -
      (1 / τ₃) * threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((k : ℤ) - 2) -
      (1 / τ₄) * threeDelayDiscrete τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w gInit ((k : ℤ) - 3)) *
      Real.exp (-(1 / τ₁))
  rw [hto1, ← (hval k).1, ← (hval k).2.1, ← (hval k).2.2.1, ← (hval k).2.2.2]

/-- Convolution sum starting at index $a \in \mathbb{Z}$ for the discrete three-delay model
(for $\tau_1, \tau_2, \tau_3, \tau_4 \neq 0$):
$$\sum_{i = a}^{n - 1} \left[w(i) - \frac{1}{\tau_2} g(i - 1) - \frac{1}{\tau_3} g(i - 2) -
\frac{1}{\tau_4} g(i - 3)\right] e^{-\frac{1}{\tau_1}(n - i)}.$$ -/
noncomputable def threeDelayDiscreteSum (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (_hτ₁ : τ₁ ≠ 0) (_hτ₂ : τ₂ ≠ 0) (_hτ₃ : τ₃ ≠ 0) (_hτ₄ : τ₄ ≠ 0)
    (w g : ℤ → ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico a n,
    (w i - (1 / τ₂) * g (i - 1) - (1 / τ₃) * g (i - 2) - (1 / τ₄) * g (i - 3)) *
      Real.exp (-(1 / τ₁) * ((n : ℝ) - i))

/-- Definitional unfolding of `Papers.arxiv_1612_08591.threeDelayDiscreteSum`. -/
lemma threeDelayDiscreteSum_def (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0)
    (w g : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g a n =
      ∑ i ∈ Finset.Ico a n,
        (w i - (1 / τ₂) * g (i - 1) - (1 / τ₃) * g (i - 2) - (1 / τ₄) * g (i - 3)) *
          Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := rfl

/-- **Recurrence-to-sum equivalence for the three-delay model**: for $\tau_1, \tau_2, \tau_3,
\tau_4 \neq 0$ and any sequence `g : ℤ → ℝ` with `g 0 = 0`, `g` satisfies the discrete three-delay
recurrence for all $k \in \mathbb{N}$ iff
$$g(n) = \sum_{i = 0}^{n - 1} \left[w(i) - \frac{1}{\tau_2} g(i - 1) - \frac{1}{\tau_3}
g(i - 2) - \frac{1}{\tau_4} g(i - 3)\right] e^{-\frac{1}{\tau_1}(n - i)}$$
for all $n \in \mathbb{N}$. -/
theorem threeDelayDiscrete_iff_sum {τ₁ τ₂ τ₃ τ₄ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {w g : ℤ → ℝ} (hg0 : g 0 = 0) :
    (∀ k : ℕ, g ((k : ℤ) + 1) = threeDelayDiscreteStep τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g k) ↔
      ∀ n : ℕ, g n = threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 0 n := by
  have hIco_last : ∀ m : ℕ, Finset.Ico (m : ℤ) ((m : ℤ) + 1) = {(m : ℤ)} := fun m ↦ by
    ext j; simp; omega
  constructor
  · intro hrec n
    induction n with
    | zero => simp [threeDelayDiscreteSum, hg0]
    | succ n ih =>
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
      rw [threeDelayDiscreteSum_def] at ih ⊢
      rw [hsucc, hrec n, sum_Ico_split_int hn0 (by omega : (n : ℤ) ≤ (n : ℤ) + 1),
        hIco_last n, Finset.sum_singleton,
        sum_Ico_shift_exp (1 / τ₁) n, ← ih,
        show ((n + 1 : ℕ) : ℝ) - ((n : ℤ) : ℝ) = 1 by push_cast; ring, mul_one]
      exact (threeDelayDiscrete_rec_step_eq τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g n).symm
  · intro hsum k
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hsucc : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    have hk_next := hsum (k + 1)
    have hk_cur := hsum k
    rw [threeDelayDiscreteSum_def] at hk_next hk_cur
    rw [hsucc, sum_Ico_split_int hk0 (by omega : (k : ℤ) ≤ (k : ℤ) + 1),
      hIco_last k, Finset.sum_singleton,
      sum_Ico_shift_exp (1 / τ₁) k, ← hk_cur] at hk_next
    rw [hk_next, show ((k + 1 : ℕ) : ℝ) - ((k : ℤ) : ℝ) = 1 by push_cast; ring, mul_one]
    exact threeDelayDiscrete_rec_step_eq τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g k

/-- **Algebraic regrouping step 1**: dropping the $i = 0$ term from
`Papers.arxiv_1612_08591.threeDelayDiscreteSum` when $w(0) = 0$ and $g(-3) = g(-2) = g(-1) = 0$. -/
theorem threeDelayDiscrete_sum_eq_line247 (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {w g : ℤ → ℝ}
    (hw0 : w 0 = 0) (hg3 : g (-3) = 0) (hg2 : g (-2) = 0) (hg1 : g (-1) = 0) (n : ℕ) :
    threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 0 n =
      threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 1 n := by
  rw [threeDelayDiscreteSum_def, threeDelayDiscreteSum_def]
  cases n with
  | zero => simp
  | succ n =>
    have hn1 : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
    have h01 : Finset.Ico (0 : ℤ) 1 = {0} := by ext k; simp; omega
    rw [sum_Ico_split_int (zero_le_one : (0 : ℤ) ≤ 1) hn1, h01]
    simp [hw0, hg1, hg2, hg3]

/-- **Algebraic regrouping step 2**: splitting the sum from $i = 1$ to $n - 1$ and reindexing
$j = i - 1$ and $j = i - 2$. -/
theorem threeDelayDiscrete_sum_eq_line252 (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) (w g : ℤ → ℝ) (n : ℕ) :
    threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 1 n =
      ∑ i ∈ Finset.Ico (1 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        (1 / τ₂) * ∑ i ∈ Finset.Ico (1 : ℤ) n,
          g (i - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        (1 / τ₃) * ∑ j ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - 1),
          g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) -
        (1 / τ₄) * ∑ j ∈ Finset.Ico (-1 : ℤ) ((n : ℤ) - 2),
          g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 2)) := by
  rw [threeDelayDiscreteSum_def]
  have hsplit : ∀ f₀ f₁ f₂ f₃ : ℤ → ℝ,
      ∑ i ∈ Finset.Ico (1 : ℤ) n, (f₀ i - f₁ i - f₂ i - f₃ i) =
        ∑ i ∈ Finset.Ico (1 : ℤ) n, f₀ i - ∑ i ∈ Finset.Ico (1 : ℤ) n, f₁ i -
        ∑ i ∈ Finset.Ico (1 : ℤ) n, f₂ i - ∑ i ∈ Finset.Ico (1 : ℤ) n, f₃ i := by
    intro f₀ f₁ f₂ f₃
    simp only [Finset.sum_sub_distrib]
  have h_expand : ∑ i ∈ Finset.Ico (1 : ℤ) n,
      (w i - (1 / τ₂) * g (i - 1) - (1 / τ₃) * g (i - 2) - (1 / τ₄) * g (i - 3)) *
        Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ i ∈ Finset.Ico (1 : ℤ) n,
        (w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
         (1 / τ₂) * (g (i - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) -
         (1 / τ₃) * (g (i - 2) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) -
         (1 / τ₄) * (g (i - 3) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_expand, hsplit, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs1 : ∑ i ∈ Finset.Ico (1 : ℤ) n,
      g (i - 2) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ j ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - 1),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
      (fun i _ ↦ ?_)
    · simp only [Finset.mem_Ico] at hi ⊢; omega
    · congr 2
      · ring_nf
      · push_cast; ring
  have hs2 : ∑ i ∈ Finset.Ico (1 : ℤ) n,
      g (i - 3) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      ∑ j ∈ Finset.Ico (-1 : ℤ) ((n : ℤ) - 2),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 2)) := by
    refine Finset.sum_bij (fun i _ ↦ i - 2) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j + 2, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
      (fun i _ ↦ ?_)
    · simp only [Finset.mem_Ico] at hi ⊢; omega
    · congr 2
      · ring_nf
      · push_cast; ring
  rw [hs1, hs2]

/-- **Algebraic regrouping step 3**: trimming $j = 0$ and $j = -1$ using $g(-2) = g(-1) = 0$. -/
theorem threeDelayDiscrete_sum_eq_line256 (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {g : ℤ → ℝ} (w : ℤ → ℝ)
    (hg2 : g (-2) = 0) (hg1 : g (-1) = 0) (n : ℕ) :
    threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 1 n =
      ∑ i ∈ Finset.Ico (1 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        (1 / τ₂) * ∑ i ∈ Finset.Ico (1 : ℤ) n,
          g (i - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        (1 / τ₃) * ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
          g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) -
        (1 / τ₄) * ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
          g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 2)) := by
  rw [threeDelayDiscrete_sum_eq_line252]
  have ht1 : ∑ j ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - 1),
      g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) := by
    rcases le_or_gt ((n : ℤ) - 1) 0 with hn | hn
    · simp [Finset.Ico_eq_empty_of_le hn, Finset.Ico_eq_empty_of_le (hn.trans zero_le_one)]
    · have h01 : Finset.Ico (0 : ℤ) 1 = {0} := by ext k; simp; omega
      rw [sum_Ico_split_int (zero_le_one : (0 : ℤ) ≤ 1) hn, h01]
      simp [hg1]
  have ht2 : ∑ j ∈ Finset.Ico (-1 : ℤ) ((n : ℤ) - 2),
      g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 2)) =
      ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 2)) := by
    rcases le_or_gt ((n : ℤ) - 2) (-1) with hn | hn
    · simp [Finset.Ico_eq_empty_of_le hn, Finset.Ico_eq_empty_of_le (by omega : (n : ℤ) - 2 ≤ 1)]
    · rcases le_or_gt ((n : ℤ) - 2) 0 with hn0 | hn0
      · have heq : Finset.Ico (-1 : ℤ) ((n : ℤ) - 2) = {-1} := by ext k; simp; omega
        rw [heq, Finset.Ico_eq_empty_of_le (by omega : (n : ℤ) - 2 ≤ 1)]
        simp [hg2]
      · have hm11 : Finset.Ico (-1 : ℤ) 1 = {-1, 0} := by ext k; simp; omega
        rw [sum_Ico_split_int (by omega : (-1 : ℤ) ≤ 1) hn0, hm11]
        simp [hg2, hg1]
  rw [ht1, ht2]

/-- **Algebraic regrouping step 4**: grouping delayed indices up to $n - 3$ and separating the
$g(n - 3)$ and $g(n - 2)$ boundary terms for all $n \in \mathbb{N}$ when
$g(-3) = g(-2) = g(-1) = g(0) = 0$. -/
theorem threeDelayDiscrete_sum_eq_line260 (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {g : ℤ → ℝ} (w : ℤ → ℝ)
    (hg3 : g (-3) = 0) (hg2 : g (-2) = 0) (hg1 : g (-1) = 0) (hg0 : g 0 = 0) (n : ℕ) :
    threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 1 n =
      ∑ i ∈ Finset.Ico (1 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        ∑ i ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2), g (i - 1) *
          ((1 / τ₂) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) +
           (1 / τ₃) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i - 1)) +
           (1 / τ₄) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i - 2))) -
        g ((n : ℤ) - 3) * ((1 / τ₂) * Real.exp (-(2 / τ₁)) + (1 / τ₃) * Real.exp (-(1 / τ₁))) -
        g ((n : ℤ) - 2) * ((1 / τ₂) * Real.exp (-(1 / τ₁))) := by
  rw [threeDelayDiscrete_sum_eq_line256 τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w hg2 hg1 n]
  have hS1 : ∑ i ∈ Finset.Ico (1 : ℤ) n,
      g (i - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) =
      (∑ i ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
        g (i - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i))) +
        g ((n : ℤ) - 3) * Real.exp (-(2 / τ₁)) +
        g ((n : ℤ) - 2) * Real.exp (-(1 / τ₁)) := by
    rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
    · interval_cases n
      · simp [hg3, hg2]
      · simp [hg2, hg1]
    · have h12 : Finset.Ico (1 : ℤ) 2 = {1} := by ext k; simp; omega
      simp [h12, hg1, hg0]
    · have h12 : (1 : ℤ) ≤ (n : ℤ) - 2 := by omega
      have h2n : (n : ℤ) - 2 ≤ (n : ℤ) := by omega
      have htail : Finset.Ico ((n : ℤ) - 2) (n : ℤ) = {(n : ℤ) - 2, (n : ℤ) - 1} := by
        ext k; simp; omega
      have hne : (n : ℤ) - 2 ≠ (n : ℤ) - 1 := by omega
      rw [sum_Ico_split_int h12 h2n, htail, Finset.sum_pair hne]
      push_cast
      have he1 : -(1 / τ₁) * ((n : ℝ) - ((n : ℝ) - 2)) = -(2 / τ₁) := by ring
      have he2 : -(1 / τ₁) * ((n : ℝ) - ((n : ℝ) - 1)) = -(1 / τ₁) := by ring
      rw [show (n : ℤ) - 2 - 1 = (n : ℤ) - 3 by ring,
        show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring, he1, he2]
      ring
  have hS2 : ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 1),
      g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) =
      (∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1))) +
        g ((n : ℤ) - 3) * Real.exp (-(1 / τ₁)) := by
    rcases le_or_gt (n : ℤ) 2 with hn2 | hn2
    · have ha : Finset.Ico (1 : ℤ) ((n : ℤ) - 1) = ∅ :=
        Finset.Ico_eq_empty_of_le (by omega)
      have hb : Finset.Ico (1 : ℤ) ((n : ℤ) - 2) = ∅ :=
        Finset.Ico_eq_empty_of_le (by omega)
      rw [ha, hb]
      have hn3 : (n : ℤ) - 3 = -3 ∨ (n : ℤ) - 3 = -2 ∨ (n : ℤ) - 3 = -1 := by omega
      rcases hn3 with h | h | h <;> simp [h, hg3, hg2, hg1]
    · have h12 : (1 : ℤ) ≤ (n : ℤ) - 2 := by omega
      have h21 : (n : ℤ) - 2 ≤ (n : ℤ) - 1 := by omega
      have htail : Finset.Ico ((n : ℤ) - 2) ((n : ℤ) - 1) = {(n : ℤ) - 2} := by
        ext k; simp; omega
      rw [sum_Ico_split_int h12 h21, htail, Finset.sum_singleton]
      push_cast
      rw [show (n : ℤ) - 2 - 1 = (n : ℤ) - 3 by ring,
        show -(1 / τ₁) * ((n : ℝ) - ((n : ℝ) - 2) - 1) = -(1 / τ₁) by ring]
  rw [hS1, hS2]
  have hcomb : (1 / τ₂) * ∑ i ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
      g (i - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) +
      (1 / τ₃) * ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 1)) +
      (1 / τ₄) * ∑ j ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2),
        g (j - 1) * Real.exp (-(1 / τ₁) * ((n : ℝ) - j - 2)) =
      ∑ i ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2), g (i - 1) *
        ((1 / τ₂) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) +
         (1 / τ₃) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i - 1)) +
         (1 / τ₄) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i - 2))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- **Algebraic regrouping step 5**: factoring $e^{-\frac{1}{\tau_1}(n - i)}$ out of the main
delayed block. -/
theorem threeDelayDiscrete_sum_eq_line268 (τ₁ τ₂ τ₃ τ₄ : ℝ)
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (hτ₃ : τ₃ ≠ 0) (hτ₄ : τ₄ ≠ 0) {g : ℤ → ℝ} (w : ℤ → ℝ)
    (hg3 : g (-3) = 0) (hg2 : g (-2) = 0) (hg1 : g (-1) = 0) (hg0 : g 0 = 0) (n : ℕ) :
    threeDelayDiscreteSum τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w g 1 n =
      ∑ i ∈ Finset.Ico (1 : ℤ) n, w i * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        ∑ i ∈ Finset.Ico (1 : ℤ) ((n : ℤ) - 2), g (i - 1) *
          ((1 / τ₂) + (1 / τ₃) * Real.exp (1 / τ₁) + (1 / τ₄) * Real.exp (2 / τ₁)) *
          Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) -
        g ((n : ℤ) - 3) * ((1 / τ₂) * Real.exp (-(2 / τ₁)) + (1 / τ₃) * Real.exp (-(1 / τ₁))) -
        g ((n : ℤ) - 2) * ((1 / τ₂) * Real.exp (-(1 / τ₁))) := by
  rw [threeDelayDiscrete_sum_eq_line260 τ₁ τ₂ τ₃ τ₄ hτ₁ hτ₂ hτ₃ hτ₄ w hg3 hg2 hg1 hg0 n]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he1 : Real.exp (-(1 / τ₁) * ((n : ℝ) - i - 1)) =
      Real.exp (1 / τ₁) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp (-(1 / τ₁) * ((n : ℝ) - i - 2)) =
      Real.exp (2 / τ₁) * Real.exp (-(1 / τ₁) * ((n : ℝ) - i)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he1, he2]
  ring

end ThreeDelayDiscrete

section Witnesses

/-- **Intended-domain non-vacuity witness** for the three-delay Banister model (with nonzero
$\tau_2, \tau_3, \tau_4$ including negative coupling parameters): with
$\tau_1 = 2, \tau_2 = -2, \tau_3 = -10/3, \tau_4 = -5$, continuous workload $w(t) = t$, and zero
history on $[-3, 0]$, there exists a unique global solution $g$ satisfying $g(1) \neq 0$, and the
discrete recurrence takes nontrivial values. -/
theorem exists_nontrivial_threeDelayBanisterSol_witness :
    ∃ g : ℝ → ℝ, EqOn g 0 (Icc (-3) 0) ∧
      IsThreeDelayBanisterSol 2 (-2) (-(10 / 3)) (-5) (fun t ↦ t) g ∧ g 1 ≠ 0 ∧
      ∃ gd : ℤ → ℝ, (∀ k ≤ 0, gd k = 0) ∧
        (∀ k : ℕ, gd ((k : ℤ) + 1) = threeDelayDiscreteStep 2 (-2) (-(10 / 3)) (-5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun i : ℤ ↦ if i = 1 then 1 else 0) gd k) ∧
        gd 2 ≠ 0 := by
  have hτ₁ : (2 : ℝ) ≠ 0 := by norm_num
  have hτ₂ : (-2 : ℝ) ≠ 0 := by norm_num
  have hτ₃ : (-(10 / 3 : ℝ)) ≠ 0 := by norm_num
  have hτ₄ : (-5 : ℝ) ≠ 0 := by norm_num
  obtain ⟨g, hg_init, hg_sol, _⟩ :=
    existsUnique_isThreeDelayBanisterSol hτ₁ hτ₂ hτ₃ hτ₄
      (w := fun t ↦ t) (φ := 0) continuousOn_id continuousOn_const
  have hg1_step : g 1 = g 0 * Real.exp (-(1 / 2) * (1 - 0)) +
      ∫ s in (0 : ℝ)..1, (s - (1 / (-2)) * g (s - 1) - (1 / (-(10 / 3))) * g (s - 2) -
        (1 / (-5)) * g (s - 3)) * Real.exp (-(1 / 2) * (1 - s)) := by
    simpa using threeDelayBanister_step_eq_of_isThreeDelayBanisterSol (w := fun t ↦ t)
      continuousOn_id hg_sol (k := 0) (t := 1) ⟨by norm_num, by norm_num⟩
  have hg1_eq : g 1 = ∫ s in (0 : ℝ)..1, s * Real.exp (-(1 / 2) * (1 - s)) := by
    have hg0 : g 0 = 0 := hg_init ⟨by norm_num, le_rfl⟩
    rw [hg1_step, hg0, zero_mul, zero_add]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hs1 : s - 1 ∈ Icc (-3 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs2 : s - 2 ∈ Icc (-3 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs3 : s - 3 ∈ Icc (-3 : ℝ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hg_init hs1, hg_init hs2, hg_init hs3]
    simp
  have hpos : 0 < g 1 := by
    rw [hg1_eq]
    have hcont : Continuous fun s : ℝ ↦ s * Real.exp (-(1 / 2) * (1 - s)) := by fun_prop
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun s hs ↦ mul_nonneg hs.1.le (Real.exp_nonneg _))
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  let wd : ℤ → ℝ := fun i ↦ if i = 1 then 1 else 0
  let gd := threeDelayDiscrete 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0
  refine ⟨g, hg_init, hg_sol, hpos.ne', gd,
    fun k hk ↦ threeDelayDiscrete_of_nonpos 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0 hk,
    threeDelayDiscrete_eq_step 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0, ?_⟩
  have hgd1 : gd 1 = 0 := by
    have h0 := threeDelayDiscrete_eq_step 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0 0
    have hz : ∀ j ≤ 0, gd j = 0 :=
      fun j hj ↦ threeDelayDiscrete_of_nonpos 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0 hj
    simpa [threeDelayDiscreteStep, wd, hz 0 le_rfl, hz (-1) (by omega),
      hz (-2) (by omega), hz (-3) (by omega)] using h0
  have hgd2 : gd 2 = Real.exp (-(1 / 2)) := by
    have h1s := threeDelayDiscrete_eq_step 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0 1
    have hz : ∀ j ≤ 0, gd j = 0 :=
      fun j hj ↦ threeDelayDiscrete_of_nonpos 2 (-2) (-(10 / 3)) (-5) hτ₁ hτ₂ hτ₃ hτ₄ wd 0 hj
    simpa [gd, threeDelayDiscreteStep, wd, hgd1, hz 0 le_rfl, hz (-1) (by omega),
      hz (-2) (by omega)] using h1s
  rw [hgd2]
  exact Real.exp_ne_zero _

end Witnesses

end Papers.arxiv_1612_08591
