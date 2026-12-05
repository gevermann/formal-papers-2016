module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# AC Power Flow and Power Injection Measurement Functions and Jacobians

This module formalizes the active/reactive power flow and power injection measurement functions and
their partial derivatives (including off-incidence zero-partial locality lemmas) from the Appendix
of Mirsad Cosovic and Dejan Vukobratovic, *Distributed Gauss-Newton Method for AC State Estimation:
A Belief Propagation Approach* (`arXiv:1605.08336v1`).

## Main Definitions

* `Papers.arxiv_1605_08336.activePowerFlow` (Appendix, `smartgrid.tex:576–581`): branch active
  power flow $h_{P_{ij}}$.
* `Papers.arxiv_1605_08336.reactivePowerFlow` (Appendix, `smartgrid.tex:595–600`): branch reactive
  power flow $h_{Q_{ij}}$.
* `Papers.arxiv_1605_08336.activePowerInjection` (Appendix, `smartgrid.tex:614–620`): bus active
  power injection $h_{P_i}$.
* `Papers.arxiv_1605_08336.reactivePowerInjection` (Appendix, `smartgrid.tex:640–645`): bus
  reactive power injection $h_{Q_i}$.

## Main Results

* `hasDerivAt_activePowerFlow_*`, `deriv_activePowerFlow_*` (`smartgrid.tex:583–592`): partial
  derivatives of $h_{P_{ij}}$.
* `hasDerivAt_reactivePowerFlow_*`, `deriv_reactivePowerFlow_*` (`smartgrid.tex:602–611`): partial
  derivatives of $h_{Q_{ij}}$.
* `hasDerivAt_activePowerInjection_*`, `deriv_activePowerInjection_*` (`smartgrid.tex:622–636`):
  partial derivatives of $h_{P_i}$.
* `hasDerivAt_reactivePowerInjection_*`, `deriv_reactivePowerInjection_*`
  (`smartgrid.tex:647–661`): partial derivatives of $h_{Q_i}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

variable {Bus : Type*}

/-! ### Private Trigonometric Differentiation Helpers -/

private theorem hasDerivAt_trigCombo_left (A B c t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.cos (s - c) + B * Real.sin (s - c))
      (-A * Real.sin (t - c) + B * Real.cos (t - c)) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (s - c)) (-Real.sin (t - c) * 1) t :=
    (Real.hasDerivAt_cos (t - c)).comp (h₂ := Real.cos) t hsub
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s - c)) (Real.cos (t - c) * 1) t :=
    (Real.hasDerivAt_sin (t - c)).comp (h₂ := Real.sin) t hsub
  exact ((hcos.const_mul A).add (hsin.const_mul B)).congr_deriv (by ring)

private theorem hasDerivAt_trigCombo_right (A B c t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.cos (c - s) + B * Real.sin (c - s))
      (A * Real.sin (c - t) - B * Real.cos (c - t)) t := by
  have hsub : HasDerivAt (fun s : ℝ => c - s) (-1) t :=
    (((hasDerivAt_const t c).sub (hasDerivAt_id t)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ => c - s) (-1) t)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (c - s)) (-Real.sin (c - t) * (-1)) t :=
    (Real.hasDerivAt_cos (c - t)).comp (h₂ := Real.cos) t hsub
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (c - s)) (Real.cos (c - t) * (-1)) t :=
    (Real.hasDerivAt_sin (c - t)).comp (h₂ := Real.sin) t hsub
  exact ((hcos.const_mul A).add (hsin.const_mul B)).congr_deriv (by ring)

private theorem hasDerivAt_sinCosDiff_left (A B c t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.sin (s - c) - B * Real.cos (s - c))
      (A * Real.cos (t - c) + B * Real.sin (t - c)) t := by
  have h := hasDerivAt_trigCombo_left (-B) A c t
  have hfn : (fun s : ℝ => -B * Real.cos (s - c) + A * Real.sin (s - c)) =
      (fun s : ℝ => A * Real.sin (s - c) - B * Real.cos (s - c)) := by
    ext s
    ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_sinCosDiff_right (A B c t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.sin (c - s) - B * Real.cos (c - s))
      (-A * Real.cos (c - t) - B * Real.sin (c - t)) t := by
  have h := hasDerivAt_trigCombo_right (-B) A c t
  have hfn : (fun s : ℝ => -B * Real.cos (c - s) + A * Real.sin (c - s)) =
      (fun s : ℝ => A * Real.sin (c - s) - B * Real.cos (c - s)) := by
    ext s
    ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

/-! ### 1. Active Power Flow (Appendix, `smartgrid.tex:576–592`) -/

/-- Branch active power flow $h_{P_{ij}}(\theta, V)$ on the branch from bus $i$ to bus $j$
(Appendix, `smartgrid.tex:576–581`). -/
def activePowerFlow (g_ij b_ij g_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) : ℝ :=
  V i ^ 2 * (g_ij + g_si) -
    V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))

/-- Unapplied definitional equation for `activePowerFlow`. -/
theorem activePowerFlow_def :
    @activePowerFlow = fun {Bus : Type*} (g_ij b_ij g_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) =>
      V i ^ 2 * (g_ij + g_si) -
        V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) := by
  unfold activePowerFlow
  rfl

/-- Evaluation rule for `activePowerFlow`. -/
@[simp]
theorem activePowerFlow_apply (g_ij b_ij g_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) :
    activePowerFlow g_ij b_ij g_si i j θ V =
      V i ^ 2 * (g_ij + g_si) -
        V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) := by
  unfold activePowerFlow
  rfl

/-- Derivative of active power flow $h_{P_{ij}}$ with respect to $\theta_i$. -/
theorem hasDerivAt_activePowerFlow_theta_i [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ i t) V)
      (V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))) (θ i) := by
  have hfn : (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ i t) V) =
      (fun t => V i ^ 2 * (g_ij + g_si) -
        V i * V j * (g_ij * Real.cos (t - θ j) + b_ij * Real.sin (t - θ j))) := by
    ext t
    simp [activePowerFlow_apply, Function.update_of_ne hij.symm]
  rw [hfn]
  have htrig := hasDerivAt_trigCombo_left g_ij b_ij (θ j) (θ i)
  have h := (hasDerivAt_const (θ i) (V i ^ 2 * (g_ij + g_si))).sub
    (htrig.const_mul (V i * V j))
  exact h.congr_deriv (by ring)

/-- Partial derivative $\partial h_{P_{ij}} / \partial \theta_i$
(Appendix, `smartgrid.tex:583–592`). -/
theorem deriv_activePowerFlow_theta_i [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ i t) V) (θ i) =
      V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)) :=
  (hasDerivAt_activePowerFlow_theta_i g_ij b_ij g_si hij θ V).deriv

/-- Derivative of active power flow $h_{P_{ij}}$ with respect to $\theta_j$. -/
theorem hasDerivAt_activePowerFlow_theta_j [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ j t) V)
      (-(V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)))) (θ j) := by
  have hfn : (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ j t) V) =
      (fun t => V i ^ 2 * (g_ij + g_si) -
        V i * V j * (g_ij * Real.cos (θ i - t) + b_ij * Real.sin (θ i - t))) := by
    ext t
    simp [activePowerFlow_apply, Function.update_of_ne hij]
  rw [hfn]
  have htrig := hasDerivAt_trigCombo_right g_ij b_ij (θ i) (θ j)
  have h := (hasDerivAt_const (θ j) (V i ^ 2 * (g_ij + g_si))).sub
    (htrig.const_mul (V i * V j))
  exact h.congr_deriv (by ring)

/-- Partial derivative $\partial h_{P_{ij}} / \partial \theta_j$
(Appendix, `smartgrid.tex:583–592`). -/
theorem deriv_activePowerFlow_theta_j [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ j t) V) (θ j) =
      -(V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))) :=
  (hasDerivAt_activePowerFlow_theta_j g_ij b_ij g_si hij θ V).deriv

/-- Derivative of active power flow $h_{P_{ij}}$ with respect to $V_i$. -/
theorem hasDerivAt_activePowerFlow_V_i [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V i t))
      (-V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) +
        2 * V i * (g_ij + g_si)) (V i) := by
  have hfn : (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V i t)) =
      (fun t => t ^ 2 * (g_ij + g_si) -
        t * (V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)))) := by
    ext t
    simp only [activePowerFlow_apply, Function.update_self, Function.update_of_ne hij.symm]
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * (g_ij + g_si))
      (2 * V i ^ (2 - 1) * (g_ij + g_si)) (V i) :=
    (hasDerivAt_pow 2 (V i)).mul_const (g_ij + g_si)
  have h2 : HasDerivAt
      (fun t : ℝ => t * (V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))))
      (V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))) (V i) :=
    hasDerivAt_mul_const _
  exact (h1.sub h2).congr_deriv (by ring)

/-- Partial derivative $\partial h_{P_{ij}} / \partial V_i$ (Appendix, `smartgrid.tex:583–592`). -/
theorem deriv_activePowerFlow_V_i [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V i t)) (V i) =
      -V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) +
        2 * V i * (g_ij + g_si) :=
  (hasDerivAt_activePowerFlow_V_i g_ij b_ij g_si hij θ V).deriv

/-- Derivative of active power flow $h_{P_{ij}}$ with respect to $V_j$. -/
theorem hasDerivAt_activePowerFlow_V_j [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V j t))
      (-V i * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))) (V j) := by
  have hfn : (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V j t)) =
      (fun t => V i ^ 2 * (g_ij + g_si) -
        t * (V i * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)))) := by
    ext t
    simp only [activePowerFlow_apply, Function.update_self, Function.update_of_ne hij]
    ring
  rw [hfn]
  have h2 : HasDerivAt
      (fun t : ℝ => t * (V i * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))))
      (V i * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))) (V j) :=
    hasDerivAt_mul_const _
  exact ((hasDerivAt_const (V j) (V i ^ 2 * (g_ij + g_si))).sub h2).congr_deriv (by ring)

/-- Partial derivative $\partial h_{P_{ij}} / \partial V_j$ (Appendix, `smartgrid.tex:583–592`). -/
theorem deriv_activePowerFlow_V_j [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V j t)) (V j) =
      -V i * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) :=
  (hasDerivAt_activePowerFlow_V_j g_ij b_ij g_si hij θ V).deriv

/-- Off-branch locality: $\partial h_{P_{ij}} / \partial \theta_k = 0$ for $k \notin \{i, j\}$. -/
theorem deriv_activePowerFlow_theta_other [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j k : Bus} (hki : k ≠ i) (hkj : k ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ k t) V) (θ k) = 0 := by
  have hfn : (fun t => activePowerFlow g_ij b_ij g_si i j (Function.update θ k t) V) =
      fun _ => activePowerFlow g_ij b_ij g_si i j θ V := by
    ext t
    simp [activePowerFlow_apply, Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
  rw [hfn, deriv_const']

/-- Off-branch locality: $\partial h_{P_{ij}} / \partial V_k = 0$ for $k \notin \{i, j\}$. -/
theorem deriv_activePowerFlow_V_other [DecidableEq Bus] (g_ij b_ij g_si : ℝ)
    {i j k : Bus} (hki : k ≠ i) (hkj : k ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V k t)) (V k) = 0 := by
  have hfn : (fun t => activePowerFlow g_ij b_ij g_si i j θ (Function.update V k t)) =
      fun _ => activePowerFlow g_ij b_ij g_si i j θ V := by
    ext t
    simp [activePowerFlow_apply, Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
  rw [hfn, deriv_const']

/-! ### 2. Reactive Power Flow (Appendix, `smartgrid.tex:595–611`) -/

/-- Branch reactive power flow $h_{Q_{ij}}(\theta, V)$ on the branch from bus $i$ to bus $j$
(Appendix, `smartgrid.tex:595–600`). -/
def reactivePowerFlow (g_ij b_ij b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) : ℝ :=
  -V i ^ 2 * (b_ij + b_si) -
    V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))

/-- Unapplied definitional equation for `reactivePowerFlow`. -/
theorem reactivePowerFlow_def :
    @reactivePowerFlow = fun {Bus : Type*} (g_ij b_ij b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) =>
      -V i ^ 2 * (b_ij + b_si) -
        V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)) := by
  unfold reactivePowerFlow
  rfl

/-- Evaluation rule for `reactivePowerFlow`. -/
@[simp]
theorem reactivePowerFlow_apply (g_ij b_ij b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) :
    reactivePowerFlow g_ij b_ij b_si i j θ V =
      -V i ^ 2 * (b_ij + b_si) -
        V i * V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)) := by
  unfold reactivePowerFlow
  rfl

/-- Derivative of reactive power flow $h_{Q_{ij}}$ with respect to $\theta_i$. -/
theorem hasDerivAt_reactivePowerFlow_theta_i [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ i t) V)
      (-V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))) (θ i) := by
  have hfn : (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ i t) V) =
      (fun t => -V i ^ 2 * (b_ij + b_si) -
        V i * V j * (g_ij * Real.sin (t - θ j) - b_ij * Real.cos (t - θ j))) := by
    ext t
    simp [reactivePowerFlow_apply, Function.update_of_ne hij.symm]
  rw [hfn]
  have htrig := hasDerivAt_sinCosDiff_left g_ij b_ij (θ j) (θ i)
  have h := (hasDerivAt_const (θ i) (-V i ^ 2 * (b_ij + b_si))).sub
    (htrig.const_mul (V i * V j))
  exact h.congr_deriv (by ring)

/-- Partial derivative $\partial h_{Q_{ij}} / \partial \theta_i$
(Appendix, `smartgrid.tex:602–611`). -/
theorem deriv_reactivePowerFlow_theta_i [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ i t) V) (θ i) =
      -V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) :=
  (hasDerivAt_reactivePowerFlow_theta_i g_ij b_ij b_si hij θ V).deriv

/-- Derivative of reactive power flow $h_{Q_{ij}}$ with respect to $\theta_j$. -/
theorem hasDerivAt_reactivePowerFlow_theta_j [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ j t) V)
      (V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j))) (θ j) := by
  have hfn : (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ j t) V) =
      (fun t => -V i ^ 2 * (b_ij + b_si) -
        V i * V j * (g_ij * Real.sin (θ i - t) - b_ij * Real.cos (θ i - t))) := by
    ext t
    simp [reactivePowerFlow_apply, Function.update_of_ne hij]
  rw [hfn]
  have htrig := hasDerivAt_sinCosDiff_right g_ij b_ij (θ i) (θ j)
  have h := (hasDerivAt_const (θ j) (-V i ^ 2 * (b_ij + b_si))).sub
    (htrig.const_mul (V i * V j))
  exact h.congr_deriv (by ring)

/-- Partial derivative $\partial h_{Q_{ij}} / \partial \theta_j$
(Appendix, `smartgrid.tex:602–611`). -/
theorem deriv_reactivePowerFlow_theta_j [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ j t) V) (θ j) =
      V i * V j * (g_ij * Real.cos (θ i - θ j) + b_ij * Real.sin (θ i - θ j)) :=
  (hasDerivAt_reactivePowerFlow_theta_j g_ij b_ij b_si hij θ V).deriv

/-- Derivative of reactive power flow $h_{Q_{ij}}$ with respect to $V_i$. -/
theorem hasDerivAt_reactivePowerFlow_V_i [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V i t))
      (-V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)) -
        2 * V i * (b_ij + b_si)) (V i) := by
  have hfn : (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V i t)) =
      (fun t => -t ^ 2 * (b_ij + b_si) -
        t * (V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)))) := by
    ext t
    simp only [reactivePowerFlow_apply, Function.update_self, Function.update_of_ne hij.symm]
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 * (b_ij + b_si))
      (-(2 * V i ^ (2 - 1)) * (b_ij + b_si)) (V i) :=
    (hasDerivAt_pow 2 (V i)).neg.mul_const (b_ij + b_si)
  have h2 : HasDerivAt
      (fun t : ℝ => t * (V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))))
      (V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))) (V i) :=
    hasDerivAt_mul_const _
  exact (h1.sub h2).congr_deriv (by ring)

/-- Partial derivative $\partial h_{Q_{ij}} / \partial V_i$ (Appendix, `smartgrid.tex:602–611`). -/
theorem deriv_reactivePowerFlow_V_i [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V i t)) (V i) =
      -V j * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)) -
        2 * V i * (b_ij + b_si) :=
  (hasDerivAt_reactivePowerFlow_V_i g_ij b_ij b_si hij θ V).deriv

/-- Derivative of reactive power flow $h_{Q_{ij}}$ with respect to $V_j$. -/
theorem hasDerivAt_reactivePowerFlow_V_j [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V j t))
      (-V i * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))) (V j) := by
  have hfn : (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V j t)) =
      (fun t => -V i ^ 2 * (b_ij + b_si) -
        t * (V i * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)))) := by
    ext t
    simp only [reactivePowerFlow_apply, Function.update_self, Function.update_of_ne hij]
    ring
  rw [hfn]
  have h2 : HasDerivAt
      (fun t : ℝ => t * (V i * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))))
      (V i * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j))) (V j) :=
    hasDerivAt_mul_const _
  exact ((hasDerivAt_const (V j) (-V i ^ 2 * (b_ij + b_si))).sub h2).congr_deriv (by ring)

/-- Partial derivative $\partial h_{Q_{ij}} / \partial V_j$ (Appendix, `smartgrid.tex:602–611`). -/
theorem deriv_reactivePowerFlow_V_j [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V j t)) (V j) =
      -V i * (g_ij * Real.sin (θ i - θ j) - b_ij * Real.cos (θ i - θ j)) :=
  (hasDerivAt_reactivePowerFlow_V_j g_ij b_ij b_si hij θ V).deriv

/-- Off-branch locality: $\partial h_{Q_{ij}} / \partial \theta_k = 0$ for $k \notin \{i, j\}$. -/
theorem deriv_reactivePowerFlow_theta_other [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j k : Bus} (hki : k ≠ i) (hkj : k ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ k t) V) (θ k) =
      0 := by
  have hfn : (fun t => reactivePowerFlow g_ij b_ij b_si i j (Function.update θ k t) V) =
      fun _ => reactivePowerFlow g_ij b_ij b_si i j θ V := by
    ext t
    simp [reactivePowerFlow_apply, Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
  rw [hfn, deriv_const']

/-- Off-branch locality: $\partial h_{Q_{ij}} / \partial V_k = 0$ for $k \notin \{i, j\}$. -/
theorem deriv_reactivePowerFlow_V_other [DecidableEq Bus] (g_ij b_ij b_si : ℝ)
    {i j k : Bus} (hki : k ≠ i) (hkj : k ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V k t)) (V k) =
      0 := by
  have hfn : (fun t => reactivePowerFlow g_ij b_ij b_si i j θ (Function.update V k t)) =
      fun _ => reactivePowerFlow g_ij b_ij b_si i j θ V := by
    ext t
    simp [reactivePowerFlow_apply, Function.update_of_ne hki.symm, Function.update_of_ne hkj.symm]
  rw [hfn, deriv_const']

/-! ### 3. Active Power Injection (Appendix, `smartgrid.tex:614–636`) -/

/-- Bus active power injection $h_{P_i}(\theta, V)$ at bus $i$ over the set $H$ of incident
buses (including $i$) (Appendix, `smartgrid.tex:614–620`). -/
def activePowerInjection (H : Finset Bus) (G B : Bus → Bus → ℝ) (i : Bus)
    (θ V : Bus → ℝ) : ℝ :=
  V i * ∑ j ∈ H, V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))

/-- Unapplied definitional equation for `activePowerInjection`. -/
theorem activePowerInjection_def :
    @activePowerInjection = fun {Bus : Type*} (H : Finset Bus) (G B : Bus → Bus → ℝ)
      (i : Bus) (θ V : Bus → ℝ) =>
        V i * ∑ j ∈ H, V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) := by
  unfold activePowerInjection
  rfl

/-- Evaluation rule for `activePowerInjection`. -/
@[simp]
theorem activePowerInjection_apply (H : Finset Bus) (G B : Bus → Bus → ℝ) (i : Bus)
    (θ V : Bus → ℝ) :
    activePowerInjection H G B i θ V =
      V i * ∑ j ∈ H, V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) := by
  unfold activePowerInjection
  rfl

/-- Derivative of active power injection $h_{P_i}$ with respect to $\theta_i$. -/
theorem hasDerivAt_activePowerInjection_theta_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerInjection H G B i (Function.update θ i t) V)
      (V i * ∑ j ∈ H.erase i,
        V j * (-G i j * Real.sin (θ i - θ j) + B i j * Real.cos (θ i - θ j))) (θ i) := by
  have hfn : (fun t => activePowerInjection H G B i (Function.update θ i t) V) =
      (fun t => V i * (V i * G i i +
        ∑ j ∈ H.erase i,
          V j * (G i j * Real.cos (t - θ j) + B i j * Real.sin (t - θ j)))) := by
    ext t
    simp only [activePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hi]
    simp only [Function.update_self, sub_self, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
      add_zero]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hsum : HasDerivAt
      (fun t => ∑ j ∈ H.erase i,
        V j * (G i j * Real.cos (t - θ j) + B i j * Real.sin (t - θ j)))
      (∑ j ∈ H.erase i,
        V j * (-G i j * Real.sin (θ i - θ j) + B i j * Real.cos (θ i - θ j))) (θ i) := by
    have h0 := HasDerivAt.sum (u := H.erase i) fun j _ =>
      (hasDerivAt_trigCombo_left (G i j) (B i j) (θ j) (θ i)).const_mul (V j)
    have hfn2 :
        (∑ j ∈ H.erase i,
          fun y : ℝ => V j * (G i j * Real.cos (y - θ j) + B i j * Real.sin (y - θ j))) =
        (fun t : ℝ => ∑ j ∈ H.erase i,
          V j * (G i j * Real.cos (t - θ j) + B i j * Real.sin (t - θ j))) := by
      ext t
      simp
    rwa [hfn2] at h0
  exact (((hasDerivAt_const (θ i) (V i * G i i)).add hsum).const_mul (V i)).congr_deriv
    (by ring)

/-- Partial derivative $\partial h_{P_i} / \partial \theta_i$
(Appendix, `smartgrid.tex:624–626`). -/
theorem deriv_activePowerInjection_theta_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerInjection H G B i (Function.update θ i t) V) (θ i) =
      V i * ∑ j ∈ H.erase i,
        V j * (-G i j * Real.sin (θ i - θ j) + B i j * Real.cos (θ i - θ j)) :=
  (hasDerivAt_activePowerInjection_theta_i G B hi θ V).deriv

/-- Derivative of active power injection $h_{P_i}$ with respect to $\theta_j$ for
$j \in H \setminus \{i\}$. -/
theorem hasDerivAt_activePowerInjection_theta_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerInjection H G B i (Function.update θ j t) V)
      (V i * V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) (θ j) := by
  have hjH : j ∈ H := Finset.mem_of_mem_erase hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hfn : (fun t => activePowerInjection H G B i (Function.update θ j t) V) =
      (fun t => V i * (V j * (G i j * Real.cos (θ i - t) + B i j * Real.sin (θ i - t)) +
        ∑ k ∈ H.erase j,
          V k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)))) := by
    ext t
    simp only [activePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hjH]
    simp only [Function.update_self, Function.update_of_ne hji.symm]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfn]
  have hterm := (hasDerivAt_trigCombo_right (G i j) (B i j) (θ i) (θ j)).const_mul (V j)
  have hconst := hasDerivAt_const (θ j)
    (∑ k ∈ H.erase j, V k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)))
  exact ((hterm.add hconst).const_mul (V i)).congr_deriv (by ring)

/-- Partial derivative $\partial h_{P_i} / \partial \theta_j$
(Appendix, `smartgrid.tex:627–628`). -/
theorem deriv_activePowerInjection_theta_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerInjection H G B i (Function.update θ j t) V) (θ j) =
      V i * V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) :=
  (hasDerivAt_activePowerInjection_theta_j G B hj θ V).deriv

/-- Derivative of active power injection $h_{P_i}$ with respect to $V_i$. -/
theorem hasDerivAt_activePowerInjection_V_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerInjection H G B i θ (Function.update V i t))
      ((∑ j ∈ H.erase i, V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) +
        2 * V i * G i i) (V i) := by
  set S : ℝ :=
    ∑ j ∈ H.erase i, V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))
  have hfn : (fun t => activePowerInjection H G B i θ (Function.update V i t)) =
      (fun t => t * (t * G i i + S)) := by
    ext t
    simp only [activePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hi]
    simp only [Function.update_self, sub_self, Real.cos_zero, mul_one, Real.sin_zero, mul_zero,
      add_zero]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => t * G i i + S) (G i i) (V i) :=
    (hasDerivAt_mul_const (G i i)).add_const S
  refine ((hasDerivAt_id (V i)).mul h1).congr_deriv ?_
  simp only [id_eq]
  ring

/-- Partial derivative $\partial h_{P_i} / \partial V_i$ (Appendix, `smartgrid.tex:629–631`). -/
theorem deriv_activePowerInjection_V_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerInjection H G B i θ (Function.update V i t)) (V i) =
      (∑ j ∈ H.erase i, V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) +
        2 * V i * G i i :=
  (hasDerivAt_activePowerInjection_V_i G B hi θ V).deriv

/-- Derivative of active power injection $h_{P_i}$ with respect to $V_j$ for
$j \in H \setminus \{i\}$. -/
theorem hasDerivAt_activePowerInjection_V_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => activePowerInjection H G B i θ (Function.update V j t))
      (V i * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) (V j) := by
  have hjH : j ∈ H := Finset.mem_of_mem_erase hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hfn : (fun t => activePowerInjection H G B i θ (Function.update V j t)) =
      (fun t => V i * (t * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) +
        ∑ k ∈ H.erase j,
          V k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)))) := by
    ext t
    simp only [activePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hjH]
    simp only [Function.update_self, Function.update_of_ne hji.symm]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfn]
  have hterm : HasDerivAt
      (fun t : ℝ => t * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)))
      (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) (V j) :=
    hasDerivAt_mul_const _
  have hconst := hasDerivAt_const (V j)
    (∑ k ∈ H.erase j, V k * (G i k * Real.cos (θ i - θ k) + B i k * Real.sin (θ i - θ k)))
  exact ((hterm.add hconst).const_mul (V i)).congr_deriv (by ring)

/-- Partial derivative $\partial h_{P_i} / \partial V_j$ (Appendix, `smartgrid.tex:632–633`). -/
theorem deriv_activePowerInjection_V_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerInjection H G B i θ (Function.update V j t)) (V j) =
      V i * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) :=
  (hasDerivAt_activePowerInjection_V_j G B hj θ V).deriv

/-- Non-incident locality: $\partial h_{P_i} / \partial \theta_k = 0$ for $k \notin H$. -/
theorem deriv_activePowerInjection_theta_other [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i k : Bus} (hi : i ∈ H) (hk : k ∉ H) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerInjection H G B i (Function.update θ k t) V) (θ k) = 0 := by
  have hki : i ≠ k := fun h => hk (h ▸ hi)
  have hfn : (fun t => activePowerInjection H G B i (Function.update θ k t) V) =
      fun _ => activePowerInjection H G B i θ V := by
    ext t
    simp only [activePowerInjection_apply, Function.update_of_ne hki]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [Function.update_of_ne hjk]
  rw [hfn, deriv_const']

/-- Non-incident locality: $\partial h_{P_i} / \partial V_k = 0$ for $k \notin H$. -/
theorem deriv_activePowerInjection_V_other [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i k : Bus} (hi : i ∈ H) (hk : k ∉ H) (θ V : Bus → ℝ) :
    deriv (fun t => activePowerInjection H G B i θ (Function.update V k t)) (V k) = 0 := by
  have hki : i ≠ k := fun h => hk (h ▸ hi)
  have hfn : (fun t => activePowerInjection H G B i θ (Function.update V k t)) =
      fun _ => activePowerInjection H G B i θ V := by
    ext t
    simp only [activePowerInjection_apply, Function.update_of_ne hki]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [Function.update_of_ne hjk]
  rw [hfn, deriv_const']

/-! ### 4. Reactive Power Injection (Appendix, `smartgrid.tex:640–661`) -/

/-- Bus reactive power injection $h_{Q_i}(\theta, V)$ at bus $i$ over the set $H$ of incident
buses (including $i$) (Appendix, `smartgrid.tex:640–645`). -/
def reactivePowerInjection (H : Finset Bus) (G B : Bus → Bus → ℝ) (i : Bus)
    (θ V : Bus → ℝ) : ℝ :=
  V i * ∑ j ∈ H, V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))

/-- Unapplied definitional equation for `reactivePowerInjection`. -/
theorem reactivePowerInjection_def :
    @reactivePowerInjection = fun {Bus : Type*} (H : Finset Bus) (G B : Bus → Bus → ℝ)
      (i : Bus) (θ V : Bus → ℝ) =>
        V i * ∑ j ∈ H, V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) := by
  unfold reactivePowerInjection
  rfl

/-- Evaluation rule for `reactivePowerInjection`. -/
@[simp]
theorem reactivePowerInjection_apply (H : Finset Bus) (G B : Bus → Bus → ℝ) (i : Bus)
    (θ V : Bus → ℝ) :
    reactivePowerInjection H G B i θ V =
      V i * ∑ j ∈ H, V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) := by
  unfold reactivePowerInjection
  rfl

/-- Derivative of reactive power injection $h_{Q_i}$ with respect to $\theta_i$. -/
theorem hasDerivAt_reactivePowerInjection_theta_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerInjection H G B i (Function.update θ i t) V)
      (V i * ∑ j ∈ H.erase i,
        V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) (θ i) := by
  have hfn : (fun t => reactivePowerInjection H G B i (Function.update θ i t) V) =
      (fun t => V i * (V i * (-B i i) +
        ∑ j ∈ H.erase i,
          V j * (G i j * Real.sin (t - θ j) - B i j * Real.cos (t - θ j)))) := by
    ext t
    simp only [reactivePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hi]
    simp only [Function.update_self, sub_self, Real.sin_zero, mul_zero, Real.cos_zero, mul_one,
      zero_sub, mul_neg]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hsum : HasDerivAt
      (fun t => ∑ j ∈ H.erase i,
        V j * (G i j * Real.sin (t - θ j) - B i j * Real.cos (t - θ j)))
      (∑ j ∈ H.erase i,
        V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j))) (θ i) := by
    have h0 := HasDerivAt.sum (u := H.erase i) fun j _ =>
      (hasDerivAt_sinCosDiff_left (G i j) (B i j) (θ j) (θ i)).const_mul (V j)
    have hfn2 :
        (∑ j ∈ H.erase i,
          fun y : ℝ => V j * (G i j * Real.sin (y - θ j) - B i j * Real.cos (y - θ j))) =
        (fun t : ℝ => ∑ j ∈ H.erase i,
          V j * (G i j * Real.sin (t - θ j) - B i j * Real.cos (t - θ j))) := by
      ext t
      simp
    rwa [hfn2] at h0
  exact (((hasDerivAt_const (θ i) (V i * (-B i i))).add hsum).const_mul (V i)).congr_deriv
    (by ring)

/-- Partial derivative $\partial h_{Q_i} / \partial \theta_i$
(Appendix, `smartgrid.tex:649–651`). -/
theorem deriv_reactivePowerInjection_theta_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerInjection H G B i (Function.update θ i t) V) (θ i) =
      V i * ∑ j ∈ H.erase i,
        V j * (G i j * Real.cos (θ i - θ j) + B i j * Real.sin (θ i - θ j)) :=
  (hasDerivAt_reactivePowerInjection_theta_i G B hi θ V).deriv

/-- Derivative of reactive power injection $h_{Q_i}$ with respect to $\theta_j$ for
$j \in H \setminus \{i\}$. -/
theorem hasDerivAt_reactivePowerInjection_theta_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerInjection H G B i (Function.update θ j t) V)
      (V i * V j * (-G i j * Real.cos (θ i - θ j) - B i j * Real.sin (θ i - θ j))) (θ j) := by
  have hjH : j ∈ H := Finset.mem_of_mem_erase hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hfn : (fun t => reactivePowerInjection H G B i (Function.update θ j t) V) =
      (fun t => V i * (V j * (G i j * Real.sin (θ i - t) - B i j * Real.cos (θ i - t)) +
        ∑ k ∈ H.erase j,
          V k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)))) := by
    ext t
    simp only [reactivePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hjH]
    simp only [Function.update_self, Function.update_of_ne hji.symm]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfn]
  have hterm := (hasDerivAt_sinCosDiff_right (G i j) (B i j) (θ i) (θ j)).const_mul (V j)
  have hconst := hasDerivAt_const (θ j)
    (∑ k ∈ H.erase j, V k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)))
  exact ((hterm.add hconst).const_mul (V i)).congr_deriv (by ring)

/-- Partial derivative $\partial h_{Q_i} / \partial \theta_j$
(Appendix, `smartgrid.tex:652–653`). -/
theorem deriv_reactivePowerInjection_theta_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerInjection H G B i (Function.update θ j t) V) (θ j) =
      V i * V j * (-G i j * Real.cos (θ i - θ j) - B i j * Real.sin (θ i - θ j)) :=
  (hasDerivAt_reactivePowerInjection_theta_j G B hj θ V).deriv

/-- Derivative of reactive power injection $h_{Q_i}$ with respect to $V_i$. -/
theorem hasDerivAt_reactivePowerInjection_V_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerInjection H G B i θ (Function.update V i t))
      ((∑ j ∈ H.erase i, V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) -
        2 * V i * B i i) (V i) := by
  set S : ℝ :=
    ∑ j ∈ H.erase i, V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))
  have hfn : (fun t => reactivePowerInjection H G B i θ (Function.update V i t)) =
      (fun t => t * (t * (-B i i) + S)) := by
    ext t
    simp only [reactivePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hi]
    simp only [Function.update_self, sub_self, Real.sin_zero, mul_zero, Real.cos_zero, mul_one,
      zero_sub, mul_neg]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => t * (-B i i) + S) (-B i i) (V i) :=
    (hasDerivAt_mul_const (-B i i)).add_const S
  refine ((hasDerivAt_id (V i)).mul h1).congr_deriv ?_
  simp only [id_eq]
  ring

/-- Partial derivative $\partial h_{Q_i} / \partial V_i$ (Appendix, `smartgrid.tex:654–656`). -/
theorem deriv_reactivePowerInjection_V_i [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i : Bus} (hi : i ∈ H) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerInjection H G B i θ (Function.update V i t)) (V i) =
      (∑ j ∈ H.erase i, V j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) -
        2 * V i * B i i :=
  (hasDerivAt_reactivePowerInjection_V_i G B hi θ V).deriv

/-- Derivative of reactive power injection $h_{Q_i}$ with respect to $V_j$ for
$j \in H \setminus \{i\}$. -/
theorem hasDerivAt_reactivePowerInjection_V_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => reactivePowerInjection H G B i θ (Function.update V j t))
      (V i * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j))) (V j) := by
  have hjH : j ∈ H := Finset.mem_of_mem_erase hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hfn : (fun t => reactivePowerInjection H G B i θ (Function.update V j t)) =
      (fun t => V i * (t * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) +
        ∑ k ∈ H.erase j,
          V k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)))) := by
    ext t
    simp only [reactivePowerInjection_apply]
    rw [← Finset.add_sum_erase H _ hjH]
    simp only [Function.update_self, Function.update_of_ne hji.symm]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfn]
  have hterm : HasDerivAt
      (fun t : ℝ => t * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)))
      (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) (V j) :=
    hasDerivAt_mul_const _
  have hconst := hasDerivAt_const (V j)
    (∑ k ∈ H.erase j, V k * (G i k * Real.sin (θ i - θ k) - B i k * Real.cos (θ i - θ k)))
  exact ((hterm.add hconst).const_mul (V i)).congr_deriv (by ring)

/-- Partial derivative $\partial h_{Q_i} / \partial V_j$ (Appendix, `smartgrid.tex:657–658`). -/
theorem deriv_reactivePowerInjection_V_j [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i j : Bus} (hj : j ∈ H.erase i) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerInjection H G B i θ (Function.update V j t)) (V j) =
      V i * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) :=
  (hasDerivAt_reactivePowerInjection_V_j G B hj θ V).deriv

/-- Non-incident locality: $\partial h_{Q_i} / \partial \theta_k = 0$ for $k \notin H$. -/
theorem deriv_reactivePowerInjection_theta_other [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i k : Bus} (hi : i ∈ H) (hk : k ∉ H) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerInjection H G B i (Function.update θ k t) V) (θ k) = 0 := by
  have hki : i ≠ k := fun h => hk (h ▸ hi)
  have hfn : (fun t => reactivePowerInjection H G B i (Function.update θ k t) V) =
      fun _ => reactivePowerInjection H G B i θ V := by
    ext t
    simp only [reactivePowerInjection_apply, Function.update_of_ne hki]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [Function.update_of_ne hjk]
  rw [hfn, deriv_const']

/-- Non-incident locality: $\partial h_{Q_i} / \partial V_k = 0$ for $k \notin H$. -/
theorem deriv_reactivePowerInjection_V_other [DecidableEq Bus] {H : Finset Bus}
    (G B : Bus → Bus → ℝ) {i k : Bus} (hi : i ∈ H) (hk : k ∉ H) (θ V : Bus → ℝ) :
    deriv (fun t => reactivePowerInjection H G B i θ (Function.update V k t)) (V k) = 0 := by
  have hki : i ≠ k := fun h => hk (h ▸ hi)
  have hfn : (fun t => reactivePowerInjection H G B i θ (Function.update V k t)) =
      fun _ => reactivePowerInjection H G B i θ V := by
    ext t
    simp only [reactivePowerInjection_apply, Function.update_of_ne hki]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [Function.update_of_ne hjk]
  rw [hfn, deriv_const']

end Papers.arxiv_1605_08336
