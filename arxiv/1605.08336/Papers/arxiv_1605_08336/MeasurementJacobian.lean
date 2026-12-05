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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1605_08336.PowerMeasurementJacobian

/-!
# Current Magnitude, Direct Measurements, and Locality of AC Jacobians

This module complements `Papers.arxiv_1605_08336.PowerMeasurementJacobian` with the remaining
measurement functions and partial derivatives from the Appendix of Mirsad Cosovic and Dejan
Vukobratovic, *Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation
Approach* (`arXiv:1605.08336v1`):

## Main Definitions

* `Papers.arxiv_1605_08336.currentParamA`, `currentParamB`, `currentParamC`, `currentParamD`,
  `branchCurrentRadicand`, `branchCurrentMag` (Appendix, `smartgrid.tex:664–679`): branch current
  magnitude $h_{I_{ij}}$.
* `Papers.arxiv_1605_08336.voltageMagMeas`, `voltageAngleMeas` (Appendix,
  `smartgrid.tex:696–702`): direct bus voltage magnitude and voltage angle measurement functions.

## Main Results

* `hasDerivAt_branchCurrentMag_*`, `deriv_branchCurrentMag_*` (Appendix, `smartgrid.tex:681–693`):
  partial derivatives of $h_{I_{ij}}$ and off-branch zero-partial locality lemmas.
* `hasDerivAt_voltageMagMeas_V_i`, `deriv_voltageMagMeas_V_i`,
  `hasDerivAt_voltageAngleMeas_theta_i`, `deriv_voltageAngleMeas_theta_i` (Appendix,
  `smartgrid.tex:696–702`): partial derivatives of direct voltage magnitude and angle measurements
  and zero-partial locality lemmas.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

variable {Bus : Type*}

/-! ### Private Differentiation Helpers -/

private theorem hasDerivAt_trigDiff_left (A B c t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.cos (s - c) - B * Real.sin (s - c))
      (-A * Real.sin (t - c) - B * Real.cos (t - c)) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - c) 1 t := (hasDerivAt_id t).sub_const c
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (s - c)) (-Real.sin (t - c) * 1) t :=
    (Real.hasDerivAt_cos (t - c)).comp (h₂ := Real.cos) t hsub
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (s - c)) (Real.cos (t - c) * 1) t :=
    (Real.hasDerivAt_sin (t - c)).comp (h₂ := Real.sin) t hsub
  exact ((hcos.const_mul A).sub (hsin.const_mul B)).congr_deriv (by ring)

private theorem hasDerivAt_trigDiff_right (A B c t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.cos (c - s) - B * Real.sin (c - s))
      (A * Real.sin (c - t) + B * Real.cos (c - t)) t := by
  have hsub : HasDerivAt (fun s : ℝ => c - s) (-1) t :=
    (((hasDerivAt_const t c).sub (hasDerivAt_id t)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ => c - s) (-1) t)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (c - s)) (-Real.sin (c - t) * (-1)) t :=
    (Real.hasDerivAt_cos (c - t)).comp (h₂ := Real.cos) t hsub
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (c - s)) (Real.cos (c - t) * (-1)) t :=
    (Real.hasDerivAt_sin (c - t)).comp (h₂ := Real.sin) t hsub
  exact ((hcos.const_mul A).sub (hsin.const_mul B)).congr_deriv (by ring)

/-! ### 5. Branch Current Magnitude (Appendix, `smartgrid.tex:664–693`) -/

/-- Branch current parameter $a = (g_{ij} + g_{si})^2 + (b_{ij} + b_{si})^2$
(Appendix, `smartgrid.tex:673`). -/
def currentParamA (g_ij b_ij g_si b_si : ℝ) : ℝ :=
  (g_ij + g_si) ^ 2 + (b_ij + b_si) ^ 2

/-- Unapplied definitional equation for `currentParamA`. -/
theorem currentParamA_def :
    @currentParamA = fun (g_ij b_ij g_si b_si : ℝ) => (g_ij + g_si) ^ 2 + (b_ij + b_si) ^ 2 := by
  unfold currentParamA
  rfl

/-- Evaluation rule for `currentParamA`. -/
@[simp]
theorem currentParamA_apply (g_ij b_ij g_si b_si : ℝ) :
    currentParamA g_ij b_ij g_si b_si = (g_ij + g_si) ^ 2 + (b_ij + b_si) ^ 2 := by
  unfold currentParamA
  rfl

/-- Branch current parameter $b = g_{ij}^2 + b_{ij}^2$ (Appendix, `smartgrid.tex:674`). -/
def currentParamB (g_ij b_ij : ℝ) : ℝ :=
  g_ij ^ 2 + b_ij ^ 2

/-- Unapplied definitional equation for `currentParamB`. -/
theorem currentParamB_def :
    @currentParamB = fun (g_ij b_ij : ℝ) => g_ij ^ 2 + b_ij ^ 2 := by
  unfold currentParamB
  rfl

/-- Evaluation rule for `currentParamB`. -/
@[simp]
theorem currentParamB_apply (g_ij b_ij : ℝ) :
    currentParamB g_ij b_ij = g_ij ^ 2 + b_ij ^ 2 := by
  unfold currentParamB
  rfl

/-- Branch current parameter $c = g_{ij}(g_{ij} + g_{si}) + b_{ij}(b_{ij} + b_{si})$
(Appendix, `smartgrid.tex:675`). -/
def currentParamC (g_ij b_ij g_si b_si : ℝ) : ℝ :=
  g_ij * (g_ij + g_si) + b_ij * (b_ij + b_si)

/-- Unapplied definitional equation for `currentParamC`. -/
theorem currentParamC_def :
    @currentParamC = fun (g_ij b_ij g_si b_si : ℝ) =>
      g_ij * (g_ij + g_si) + b_ij * (b_ij + b_si) := by
  unfold currentParamC
  rfl

/-- Evaluation rule for `currentParamC`. -/
@[simp]
theorem currentParamC_apply (g_ij b_ij g_si b_si : ℝ) :
    currentParamC g_ij b_ij g_si b_si = g_ij * (g_ij + g_si) + b_ij * (b_ij + b_si) := by
  unfold currentParamC
  rfl

/-- Branch current parameter $d = g_{ij} b_{si} - b_{ij} g_{si}$
(Appendix, `smartgrid.tex:676`). -/
def currentParamD (g_ij b_ij g_si b_si : ℝ) : ℝ :=
  g_ij * b_si - b_ij * g_si

/-- Unapplied definitional equation for `currentParamD`. -/
theorem currentParamD_def :
    @currentParamD = fun (g_ij b_ij g_si b_si : ℝ) => g_ij * b_si - b_ij * g_si := by
  unfold currentParamD
  rfl

/-- Evaluation rule for `currentParamD`. -/
@[simp]
theorem currentParamD_apply (g_ij b_ij g_si b_si : ℝ) :
    currentParamD g_ij b_ij g_si b_si = g_ij * b_si - b_ij * g_si := by
  unfold currentParamD
  rfl

/-- Squared branch current magnitude $a V_i^2 + b V_j^2 - 2 V_i V_j (c \cos\theta_{ij} -
d \sin\theta_{ij})$ (Appendix, `smartgrid.tex:666–667`). -/
def branchCurrentRadicand (g_ij b_ij g_si b_si : ℝ) (i j : Bus)
    (θ V : Bus → ℝ) : ℝ :=
  currentParamA g_ij b_ij g_si b_si * V i ^ 2 + currentParamB g_ij b_ij * V j ^ 2 -
    2 * V i * V j *
      (currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j) -
        currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j))

/-- Unapplied definitional equation for `branchCurrentRadicand`. -/
theorem branchCurrentRadicand_def :
    @branchCurrentRadicand = fun {Bus : Type*} (g_ij b_ij g_si b_si : ℝ) (i j : Bus)
      (θ V : Bus → ℝ) =>
        currentParamA g_ij b_ij g_si b_si * V i ^ 2 + currentParamB g_ij b_ij * V j ^ 2 -
          2 * V i * V j *
            (currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j) -
              currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j)) := by
  unfold branchCurrentRadicand
  rfl

/-- Evaluation rule for `branchCurrentRadicand`. -/
@[simp]
theorem branchCurrentRadicand_apply (g_ij b_ij g_si b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) :
    branchCurrentRadicand g_ij b_ij g_si b_si i j θ V =
      currentParamA g_ij b_ij g_si b_si * V i ^ 2 + currentParamB g_ij b_ij * V j ^ 2 -
        2 * V i * V j *
          (currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j) -
            currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j)) := by
  unfold branchCurrentRadicand
  rfl

/-- Branch current magnitude $h_{I_{ij}}(\theta, V)$ on the branch from bus $i$ to bus $j$
(Appendix, `smartgrid.tex:666–667`). -/
def branchCurrentMag (g_ij b_ij g_si b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) : ℝ :=
  Real.sqrt (branchCurrentRadicand g_ij b_ij g_si b_si i j θ V)

/-- Unapplied definitional equation for `branchCurrentMag`. -/
theorem branchCurrentMag_def :
    @branchCurrentMag = fun {Bus : Type*} (g_ij b_ij g_si b_si : ℝ) (i j : Bus)
      (θ V : Bus → ℝ) =>
        Real.sqrt (branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) := by
  unfold branchCurrentMag
  rfl

/-- Evaluation rule for `branchCurrentMag`. -/
@[simp]
theorem branchCurrentMag_apply (g_ij b_ij g_si b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) :
    branchCurrentMag g_ij b_ij g_si b_si i j θ V =
      Real.sqrt (branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) := by
  unfold branchCurrentMag
  rfl

/-- The squared branch current magnitude `branchCurrentRadicand` is always nonnegative. -/
theorem branchCurrentRadicand_nonneg (g_ij b_ij g_si b_si : ℝ) (i j : Bus) (θ V : Bus → ℝ) :
    0 ≤ branchCurrentRadicand g_ij b_ij g_si b_si i j θ V := by
  have hid : branchCurrentRadicand g_ij b_ij g_si b_si i j θ V =
      ((g_ij + g_si) * V i * Real.cos (θ i) - (b_ij + b_si) * V i * Real.sin (θ i) -
        g_ij * V j * Real.cos (θ j) + b_ij * V j * Real.sin (θ j)) ^ 2 +
      ((g_ij + g_si) * V i * Real.sin (θ i) + (b_ij + b_si) * V i * Real.cos (θ i) -
        g_ij * V j * Real.sin (θ j) - b_ij * V j * Real.cos (θ j)) ^ 2 := by
    simp only [branchCurrentRadicand_apply, currentParamA_apply, currentParamB_apply,
      currentParamC_apply, currentParamD_apply, Real.cos_sub, Real.sin_sub]
    have h1 := Real.sin_sq_add_cos_sq (θ i)
    have h2 := Real.sin_sq_add_cos_sq (θ j)
    linear_combination
      (-(((g_ij + g_si) ^ 2 + (b_ij + b_si) ^ 2) * V i ^ 2)) * h1 -
        ((g_ij ^ 2 + b_ij ^ 2) * V j ^ 2) * h2
  rw [hid]
  positivity

private theorem hasDerivAt_branchCurrentRadicand_theta_i [DecidableEq Bus]
    (g_ij b_ij g_si b_si : ℝ) {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j (Function.update θ i t) V)
      (2 * V i * V j *
        (currentParamD g_ij b_ij g_si b_si * Real.cos (θ i - θ j) +
          currentParamC g_ij b_ij g_si b_si * Real.sin (θ i - θ j))) (θ i) := by
  set a := currentParamA g_ij b_ij g_si b_si
  set b := currentParamB g_ij b_ij
  set c := currentParamC g_ij b_ij g_si b_si
  set d := currentParamD g_ij b_ij g_si b_si
  have hfn : (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j (Function.update θ i t) V) =
      (fun t => a * V i ^ 2 + b * V j ^ 2 -
        2 * V i * V j * (c * Real.cos (t - θ j) - d * Real.sin (t - θ j))) := by
    ext t
    simp [branchCurrentRadicand_apply, a, b, c, d, Function.update_of_ne hij.symm]
  rw [hfn]
  have htrig := hasDerivAt_trigDiff_left c d (θ j) (θ i)
  have h := (hasDerivAt_const (θ i) (a * V i ^ 2 + b * V j ^ 2)).sub
    (htrig.const_mul (2 * V i * V j))
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_branchCurrentRadicand_theta_j [DecidableEq Bus]
    (g_ij b_ij g_si b_si : ℝ) {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j (Function.update θ j t) V)
      (-(2 * V i * V j *
        (currentParamD g_ij b_ij g_si b_si * Real.cos (θ i - θ j) +
          currentParamC g_ij b_ij g_si b_si * Real.sin (θ i - θ j)))) (θ j) := by
  set a := currentParamA g_ij b_ij g_si b_si
  set b := currentParamB g_ij b_ij
  set c := currentParamC g_ij b_ij g_si b_si
  set d := currentParamD g_ij b_ij g_si b_si
  have hfn : (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j (Function.update θ j t) V) =
      (fun t => a * V i ^ 2 + b * V j ^ 2 -
        2 * V i * V j * (c * Real.cos (θ i - t) - d * Real.sin (θ i - t))) := by
    ext t
    simp [branchCurrentRadicand_apply, a, b, c, d, Function.update_of_ne hij]
  rw [hfn]
  have htrig := hasDerivAt_trigDiff_right c d (θ i) (θ j)
  have h := (hasDerivAt_const (θ j) (a * V i ^ 2 + b * V j ^ 2)).sub
    (htrig.const_mul (2 * V i * V j))
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_branchCurrentRadicand_V_i [DecidableEq Bus]
    (g_ij b_ij g_si b_si : ℝ) {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j θ (Function.update V i t))
      (2 * (V j * (currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j) -
        currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j)) +
        currentParamA g_ij b_ij g_si b_si * V i)) (V i) := by
  set a := currentParamA g_ij b_ij g_si b_si
  set b := currentParamB g_ij b_ij
  set c := currentParamC g_ij b_ij g_si b_si
  set d := currentParamD g_ij b_ij g_si b_si
  have hfn : (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j θ (Function.update V i t)) =
      (fun t => a * t ^ 2 + b * V j ^ 2 -
        t * (2 * V j * (c * Real.cos (θ i - θ j) - d * Real.sin (θ i - θ j)))) := by
    ext t
    simp only [branchCurrentRadicand_apply, a, b, c, d, Function.update_self,
      Function.update_of_ne hij.symm]
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2 + b * V j ^ 2)
      (a * (2 * V i ^ (2 - 1))) (V i) :=
    ((hasDerivAt_pow 2 (V i)).const_mul a).add_const (b * V j ^ 2)
  have h2 : HasDerivAt
      (fun t : ℝ => t * (2 * V j * (c * Real.cos (θ i - θ j) - d * Real.sin (θ i - θ j))))
      (2 * V j * (c * Real.cos (θ i - θ j) - d * Real.sin (θ i - θ j))) (V i) :=
    hasDerivAt_mul_const _
  exact (h1.sub h2).congr_deriv (by ring)

private theorem hasDerivAt_branchCurrentRadicand_V_j [DecidableEq Bus]
    (g_ij b_ij g_si b_si : ℝ) {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j θ (Function.update V j t))
      (2 * (V i * (currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j) -
        currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j)) +
        currentParamB g_ij b_ij * V j)) (V j) := by
  set a := currentParamA g_ij b_ij g_si b_si
  set b := currentParamB g_ij b_ij
  set c := currentParamC g_ij b_ij g_si b_si
  set d := currentParamD g_ij b_ij g_si b_si
  have hfn : (fun t => branchCurrentRadicand g_ij b_ij g_si b_si i j θ (Function.update V j t)) =
      (fun t => a * V i ^ 2 + b * t ^ 2 -
        t * (2 * V i * (c * Real.cos (θ i - θ j) - d * Real.sin (θ i - θ j)))) := by
    ext t
    simp only [branchCurrentRadicand_apply, a, b, c, d, Function.update_self,
      Function.update_of_ne hij]
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => a * V i ^ 2 + b * t ^ 2)
      (b * (2 * V j ^ (2 - 1))) (V j) :=
    ((hasDerivAt_pow 2 (V j)).const_mul b).const_add (a * V i ^ 2)
  have h2 : HasDerivAt
      (fun t : ℝ => t * (2 * V i * (c * Real.cos (θ i - θ j) - d * Real.sin (θ i - θ j))))
      (2 * V i * (c * Real.cos (θ i - θ j) - d * Real.sin (θ i - θ j))) (V j) :=
    hasDerivAt_mul_const _
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_sqrt_of_radicand {f r : ℝ → ℝ} {x₀ d val d' : ℝ}
    (hf : ∀ t, f t = Real.sqrt (r t)) (hx₀ : r x₀ = val) (hpos : 0 < val)
    (hr : HasDerivAt r d x₀) (hd : d / (2 * Real.sqrt val) = d') :
    HasDerivAt f d' x₀ := by
  have hfn : f = fun t ↦ Real.sqrt (r t) := funext hf
  rw [hfn]
  have hne : r x₀ ≠ 0 := hx₀ ▸ ne_of_gt hpos
  refine (hr.sqrt hne).congr_deriv ?_
  rw [hx₀, hd]

/-- Derivative of branch current magnitude $h_{I_{ij}}$ with respect to $\theta_i$. -/
theorem hasDerivAt_branchCurrentMag_theta_i [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    HasDerivAt (fun t => branchCurrentMag g_ij b_ij g_si b_si i j (Function.update θ i t) V)
      ((V i * V j *
        (currentParamD g_ij b_ij g_si b_si * Real.cos (θ i - θ j) +
          currentParamC g_ij b_ij g_si b_si * Real.sin (θ i - θ j))) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V) (θ i) := by
  refine hasDerivAt_sqrt_of_radicand
    (fun t ↦ branchCurrentMag_apply g_ij b_ij g_si b_si i j (Function.update θ i t) V)
    (by simp) hpos (hasDerivAt_branchCurrentRadicand_theta_i g_ij b_ij g_si b_si hij θ V) ?_
  rw [branchCurrentMag_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Partial derivative $\partial h_{I_{ij}} / \partial \theta_i$
(Appendix, `smartgrid.tex:681–693`). -/
theorem deriv_branchCurrentMag_theta_i [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    deriv (fun t => branchCurrentMag g_ij b_ij g_si b_si i j (Function.update θ i t) V) (θ i) =
      (V i * V j *
        (currentParamD g_ij b_ij g_si b_si * Real.cos (θ i - θ j) +
          currentParamC g_ij b_ij g_si b_si * Real.sin (θ i - θ j))) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V :=
  (hasDerivAt_branchCurrentMag_theta_i g_ij b_ij g_si b_si hij θ V hpos).deriv

/-- Derivative of branch current magnitude $h_{I_{ij}}$ with respect to $\theta_j$. -/
theorem hasDerivAt_branchCurrentMag_theta_j [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    HasDerivAt (fun t => branchCurrentMag g_ij b_ij g_si b_si i j (Function.update θ j t) V)
      (-(V i * V j *
        (currentParamD g_ij b_ij g_si b_si * Real.cos (θ i - θ j) +
          currentParamC g_ij b_ij g_si b_si * Real.sin (θ i - θ j))) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V) (θ j) := by
  refine hasDerivAt_sqrt_of_radicand
    (fun t ↦ branchCurrentMag_apply g_ij b_ij g_si b_si i j (Function.update θ j t) V)
    (by simp) hpos (hasDerivAt_branchCurrentRadicand_theta_j g_ij b_ij g_si b_si hij θ V) ?_
  rw [branchCurrentMag_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Partial derivative $\partial h_{I_{ij}} / \partial \theta_j$
(Appendix, `smartgrid.tex:681–693`). -/
theorem deriv_branchCurrentMag_theta_j [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    deriv (fun t => branchCurrentMag g_ij b_ij g_si b_si i j (Function.update θ j t) V) (θ j) =
      -(V i * V j *
        (currentParamD g_ij b_ij g_si b_si * Real.cos (θ i - θ j) +
          currentParamC g_ij b_ij g_si b_si * Real.sin (θ i - θ j))) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V :=
  (hasDerivAt_branchCurrentMag_theta_j g_ij b_ij g_si b_si hij θ V hpos).deriv

/-- Derivative of branch current magnitude $h_{I_{ij}}$ with respect to $V_i$. -/
theorem hasDerivAt_branchCurrentMag_V_i [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    HasDerivAt (fun t => branchCurrentMag g_ij b_ij g_si b_si i j θ (Function.update V i t))
      ((V j * (currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j) -
        currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j)) +
        currentParamA g_ij b_ij g_si b_si * V i) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V) (V i) := by
  refine hasDerivAt_sqrt_of_radicand
    (fun t ↦ branchCurrentMag_apply g_ij b_ij g_si b_si i j θ (Function.update V i t))
    (by simp) hpos (hasDerivAt_branchCurrentRadicand_V_i g_ij b_ij g_si b_si hij θ V) ?_
  rw [branchCurrentMag_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Partial derivative $\partial h_{I_{ij}} / \partial V_i$ (Appendix, `smartgrid.tex:681–693`). -/
theorem deriv_branchCurrentMag_V_i [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    deriv (fun t => branchCurrentMag g_ij b_ij g_si b_si i j θ (Function.update V i t)) (V i) =
      (V j * (currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j) -
        currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j)) +
        currentParamA g_ij b_ij g_si b_si * V i) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V :=
  (hasDerivAt_branchCurrentMag_V_i g_ij b_ij g_si b_si hij θ V hpos).deriv

/-- Derivative of branch current magnitude $h_{I_{ij}}$ with respect to $V_j$. -/
theorem hasDerivAt_branchCurrentMag_V_j [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    HasDerivAt (fun t => branchCurrentMag g_ij b_ij g_si b_si i j θ (Function.update V j t))
      ((V i * (currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j) -
        currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j)) +
        currentParamB g_ij b_ij * V j) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V) (V j) := by
  refine hasDerivAt_sqrt_of_radicand
    (fun t ↦ branchCurrentMag_apply g_ij b_ij g_si b_si i j θ (Function.update V j t))
    (by simp) hpos (hasDerivAt_branchCurrentRadicand_V_j g_ij b_ij g_si b_si hij θ V) ?_
  rw [branchCurrentMag_apply]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Partial derivative $\partial h_{I_{ij}} / \partial V_j$ (Appendix, `smartgrid.tex:681–693`). -/
theorem deriv_branchCurrentMag_V_j [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j : Bus} (hij : i ≠ j) (θ V : Bus → ℝ)
    (hpos : 0 < branchCurrentRadicand g_ij b_ij g_si b_si i j θ V) :
    deriv (fun t => branchCurrentMag g_ij b_ij g_si b_si i j θ (Function.update V j t)) (V j) =
      (V i * (currentParamD g_ij b_ij g_si b_si * Real.sin (θ i - θ j) -
        currentParamC g_ij b_ij g_si b_si * Real.cos (θ i - θ j)) +
        currentParamB g_ij b_ij * V j) /
        branchCurrentMag g_ij b_ij g_si b_si i j θ V :=
  (hasDerivAt_branchCurrentMag_V_j g_ij b_ij g_si b_si hij θ V hpos).deriv

/-- Off-branch locality: $\partial h_{I_{ij}} / \partial \theta_k = 0$ for $k \notin \{i, j\}$. -/
theorem deriv_branchCurrentMag_theta_other [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j k : Bus} (hki : k ≠ i) (hkj : k ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => branchCurrentMag g_ij b_ij g_si b_si i j (Function.update θ k t) V) (θ k) =
      0 := by
  have hfn : (fun t => branchCurrentMag g_ij b_ij g_si b_si i j (Function.update θ k t) V) =
      fun _ => branchCurrentMag g_ij b_ij g_si b_si i j θ V := by
    ext t
    simp [branchCurrentMag_apply, branchCurrentRadicand_apply, Function.update_of_ne hki.symm,
      Function.update_of_ne hkj.symm]
  rw [hfn, deriv_const']

/-- Off-branch locality: $\partial h_{I_{ij}} / \partial V_k = 0$ for $k \notin \{i, j\}$. -/
theorem deriv_branchCurrentMag_V_other [DecidableEq Bus] (g_ij b_ij g_si b_si : ℝ)
    {i j k : Bus} (hki : k ≠ i) (hkj : k ≠ j) (θ V : Bus → ℝ) :
    deriv (fun t => branchCurrentMag g_ij b_ij g_si b_si i j θ (Function.update V k t)) (V k) =
      0 := by
  have hfn : (fun t => branchCurrentMag g_ij b_ij g_si b_si i j θ (Function.update V k t)) =
      fun _ => branchCurrentMag g_ij b_ij g_si b_si i j θ V := by
    ext t
    simp [branchCurrentMag_apply, branchCurrentRadicand_apply, Function.update_of_ne hki.symm,
      Function.update_of_ne hkj.symm]
  rw [hfn, deriv_const']

/-! ### 6. Direct Voltage Magnitude and Angle Measurements (Appendix, `smartgrid.tex:696–702`) -/

/-- Direct bus voltage magnitude measurement function $h_{V_i}(\theta, V) = V_i$
(Appendix, `smartgrid.tex:696–702`). -/
def voltageMagMeas (i : Bus) (_θ V : Bus → ℝ) : ℝ :=
  V i

/-- Unapplied definitional equation for `voltageMagMeas`. -/
theorem voltageMagMeas_def :
    @voltageMagMeas = fun {Bus : Type*} (i : Bus) (_θ V : Bus → ℝ) => V i := by
  unfold voltageMagMeas
  rfl

/-- Evaluation rule for `voltageMagMeas`. -/
@[simp]
theorem voltageMagMeas_apply (i : Bus) (θ V : Bus → ℝ) :
    voltageMagMeas i θ V = V i := by
  unfold voltageMagMeas
  rfl

/-- Derivative of direct voltage magnitude measurement $V_i$ with respect to $V_i$. -/
theorem hasDerivAt_voltageMagMeas_V_i [DecidableEq Bus] (i : Bus) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => voltageMagMeas i θ (Function.update V i t)) 1 (V i) := by
  have hfn : (fun t => voltageMagMeas i θ (Function.update V i t)) = id := by
    ext t
    simp [voltageMagMeas_apply]
  rw [hfn]
  exact hasDerivAt_id (V i)

/-- Partial derivative $\partial V_i / \partial V_i = 1$ (Appendix, `smartgrid.tex:696–702`). -/
theorem deriv_voltageMagMeas_V_i [DecidableEq Bus] (i : Bus) (θ V : Bus → ℝ) :
    deriv (fun t => voltageMagMeas i θ (Function.update V i t)) (V i) = 1 :=
  (hasDerivAt_voltageMagMeas_V_i i θ V).deriv

/-- Zero partial derivative $\partial V_i / \partial \theta_k = 0$ for any bus $k$. -/
theorem deriv_voltageMagMeas_theta [DecidableEq Bus] (i k : Bus) (θ V : Bus → ℝ) :
    deriv (fun t => voltageMagMeas i (Function.update θ k t) V) (θ k) = 0 := by
  have hfn : (fun t => voltageMagMeas i (Function.update θ k t) V) =
      fun _ => voltageMagMeas i θ V := by
    ext t
    simp [voltageMagMeas_apply]
  rw [hfn, deriv_const']

/-- Zero partial derivative $\partial V_i / \partial V_k = 0$ for $k \ne i$. -/
theorem deriv_voltageMagMeas_V_other [DecidableEq Bus] {i k : Bus} (hki : k ≠ i)
    (θ V : Bus → ℝ) :
    deriv (fun t => voltageMagMeas i θ (Function.update V k t)) (V k) = 0 := by
  have hfn : (fun t => voltageMagMeas i θ (Function.update V k t)) =
      fun _ => voltageMagMeas i θ V := by
    ext t
    simp [voltageMagMeas_apply, Function.update_of_ne hki.symm]
  rw [hfn, deriv_const']

/-- Direct bus voltage angle measurement function $h_{\theta_i}(\theta, V) = \theta_i$
(Appendix, `smartgrid.tex:696–702`). -/
def voltageAngleMeas (i : Bus) (θ _V : Bus → ℝ) : ℝ :=
  θ i

/-- Unapplied definitional equation for `voltageAngleMeas`. -/
theorem voltageAngleMeas_def :
    @voltageAngleMeas = fun {Bus : Type*} (i : Bus) (θ _V : Bus → ℝ) => θ i := by
  unfold voltageAngleMeas
  rfl

/-- Evaluation rule for `voltageAngleMeas`. -/
@[simp]
theorem voltageAngleMeas_apply (i : Bus) (θ V : Bus → ℝ) :
    voltageAngleMeas i θ V = θ i := by
  unfold voltageAngleMeas
  rfl

/-- Derivative of direct voltage angle measurement $\theta_i$ with respect to $\theta_i$. -/
theorem hasDerivAt_voltageAngleMeas_theta_i [DecidableEq Bus] (i : Bus) (θ V : Bus → ℝ) :
    HasDerivAt (fun t => voltageAngleMeas i (Function.update θ i t) V) 1 (θ i) := by
  have hfn : (fun t => voltageAngleMeas i (Function.update θ i t) V) = id := by
    ext t
    simp [voltageAngleMeas_apply]
  rw [hfn]
  exact hasDerivAt_id (θ i)

/-- Partial derivative $\partial \theta_i / \partial \theta_i = 1$
(Appendix, `smartgrid.tex:696–702`). -/
theorem deriv_voltageAngleMeas_theta_i [DecidableEq Bus] (i : Bus) (θ V : Bus → ℝ) :
    deriv (fun t => voltageAngleMeas i (Function.update θ i t) V) (θ i) = 1 :=
  (hasDerivAt_voltageAngleMeas_theta_i i θ V).deriv

/-- Zero partial derivative $\partial \theta_i / \partial \theta_k = 0$ for $k \ne i$. -/
theorem deriv_voltageAngleMeas_theta_other [DecidableEq Bus] {i k : Bus} (hki : k ≠ i)
    (θ V : Bus → ℝ) :
    deriv (fun t => voltageAngleMeas i (Function.update θ k t) V) (θ k) = 0 := by
  have hfn : (fun t => voltageAngleMeas i (Function.update θ k t) V) =
      fun _ => voltageAngleMeas i θ V := by
    ext t
    simp [voltageAngleMeas_apply, Function.update_of_ne hki.symm]
  rw [hfn, deriv_const']

/-- Zero partial derivative $\partial \theta_i / \partial V_k = 0$ for any bus $k$. -/
theorem deriv_voltageAngleMeas_V [DecidableEq Bus] (i k : Bus) (θ V : Bus → ℝ) :
    deriv (fun t => voltageAngleMeas i θ (Function.update V k t)) (V k) = 0 := by
  have hfn : (fun t => voltageAngleMeas i θ (Function.update V k t)) =
      fun _ => voltageAngleMeas i θ V := by
    ext t
    simp [voltageAngleMeas_apply]
  rw [hfn, deriv_const']

end Papers.arxiv_1605_08336
