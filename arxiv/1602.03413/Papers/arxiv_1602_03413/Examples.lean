module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bülent Altunkaya, Ferdağ Kahraman Aksoyak,
   Levent Kula, Cahit Aytekin, "On rectifying slant helices in Euclidean 3-space",
   arXiv:1602.03413 (v2), https://arxiv.org/abs/1602.03413. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1602_03413.ConicalFamily

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem

/-!
# Explicit Examples of Conical Rectifying Slant Helices

This module formalizes Examples 1 and 2 of Section 3 (`Rectifying Slant Helices in E^3`) of
Altunkaya, Aksoyak, Kula, and Aytekin, *On rectifying slant helices in Euclidean 3-space*
(`arXiv:1602.03413v2`), instantiating the conical rectifying slant helix family
`rectifyingSlantHelixCurve`:

1. **Example 1** (`exampleOneAngle`, `exampleOneCurve`, `exampleOneCurve_eq`,
   `frenetCurvature_exampleOneCurve`, `frenetTorsion_exampleOneCurve`,
   `exampleOneCurve_lies_on_cone`, `isRectifyingSlantHelixOn_exampleOneCurve`):
   for $c_1 = 1$, $c_2 = 0$, and $\theta = \arccos(1/3)$ ($\tan \theta = 2\sqrt{2}$),
   $$\alpha(s) = \left(-\frac{1}{3}\sqrt{s^2 + 1}\cos(3\arctan s),\
     -\frac{1}{3}\sqrt{s^2 + 1}\sin(3\arctan s),\
     \frac{2\sqrt{2}}{3}\sqrt{s^2 + 1}\right)$$
   has curvature $\kappa(s) = 2\sqrt{2}/(s^2 + 1)^{3/2}$, torsion
   $\tau(s) = 2\sqrt{2} s/(s^2 + 1)^{3/2}$, and lies on the cone $8(x^2 + y^2) = z^2$.
2. **Example 2** (`exampleTwoAngle`, `exampleTwoCurve`, `exampleTwoCurve_eq`,
   `frenetCurvature_exampleTwoCurve`, `frenetTorsion_exampleTwoCurve`,
   `exampleTwoCurve_lies_on_cone`, `isRectifyingSlantHelixOn_exampleTwoCurve`):
   for $c_1 = 1/2$, $c_2 = -1/5$, and $\theta = \arccos(1/10)$ ($\tan \theta = \sqrt{99} =
   3\sqrt{11}$),
   $$\beta(s) = \frac{1}{5}\sqrt{\left(\frac{s}{2} - \frac{1}{5}\right)^2 + 1}
     \left(-\cos\!\left(10\arctan\!\left(\frac{s}{2} - \frac{1}{5}\right)\right),\
     -\sin\!\left(10\arctan\!\left(\frac{s}{2} - \frac{1}{5}\right)\right),\
     3\sqrt{11}\right)$$
   has curvature $\kappa(s) = 1500\sqrt{11}/(5s(5s - 4) + 104)^{3/2}$, torsion
   $\tau(s) = 150\sqrt{11}(5s - 2)/(5s(5s - 4) + 104)^{3/2}$, and lies on the cone
   $99(x^2 + y^2) = z^2$.

## Main declarations

- `Papers.arxiv_1602_03413.exampleOneAngle`, `Papers.arxiv_1602_03413.exampleOneCurve`:
  slant angle and curve of Example 1 ($c_1 = 1, c_2 = 0, \cos\theta = 1/3$).
- `Papers.arxiv_1602_03413.exampleOneCurve_eq`,
  `Papers.arxiv_1602_03413.frenetCurvature_exampleOneCurve`,
  `Papers.arxiv_1602_03413.frenetTorsion_exampleOneCurve`,
  `Papers.arxiv_1602_03413.exampleOneCurve_lies_on_cone`: explicit position vector, curvature,
  torsion, and cone equation $8(x^2 + y^2) = z^2$ for Example 1.
- `Papers.arxiv_1602_03413.exampleTwoAngle`, `Papers.arxiv_1602_03413.exampleTwoCurve`:
  slant angle and curve of Example 2 ($c_1 = 1/2, c_2 = -1/5, \cos\theta = 1/10$).
- `Papers.arxiv_1602_03413.exampleTwoCurve_eq`,
  `Papers.arxiv_1602_03413.frenetCurvature_exampleTwoCurve`,
  `Papers.arxiv_1602_03413.frenetTorsion_exampleTwoCurve`,
  `Papers.arxiv_1602_03413.exampleTwoCurve_lies_on_cone`: explicit position vector, curvature,
  torsion, and cone equation $99(x^2 + y^2) = z^2$ for Example 2.

## Source correspondence

- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:347-375` (Example 1):
  `exampleOneAngle`, `exampleOneCurve`, `exampleOneCurve_eq`,
  `frenetCurvature_exampleOneCurve`, `frenetTorsion_exampleOneCurve`,
  `exampleOneCurve_lies_on_cone`, `isRectifyingSlantHelixOn_exampleOneCurve`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:377-411` (Example 2):
  `exampleTwoAngle`, `exampleTwoCurve`, `exampleTwoCurve_eq`,
  `frenetCurvature_exampleTwoCurve`, `frenetTorsion_exampleTwoCurve`,
  `exampleTwoCurve_lies_on_cone`, `isRectifyingSlantHelixOn_exampleTwoCurve`.

## Formalization notes

- Example 2 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:381-383`): when factoring
  $1/5$ out of $\beta(s)$ from Equation (11) with $c_1 = 1/2$ and $\sin\theta = 3\sqrt{11}/10$,
  the third coordinate $-(-2)\sin\theta = 3\sqrt{11}/5$ is printed inside the $(1/5)(\cdots)$
  brackets as $3\sqrt{11}/5$ (which would give $3\sqrt{11}/25$) rather than $3\sqrt{11}$;
  `exampleTwoCurve_eq` states the adjusted third entry $3\sqrt{11}$ inside the $1/5$ factor.
- The witnesses at the end of this module record the translation example for Theorem 3, the
  signed-torsion evaluation for Lemma 1, and the printed third-coordinate evaluation for
  Example 2; see `README.md` (`## Formalization Notes`).
-/

public section

open Set WithLp InnerProductGeometry
open scoped RealInnerProductSpace

namespace Papers.arxiv_1602_03413

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Example 1: $c_1 = 1$, $c_2 = 0$, $\cos \theta = 1 / 3$ -/

/-- The slant angle $\theta_1 = \arccos(1/3)$ of Example 1. -/
noncomputable def exampleOneAngle : ℝ :=
  Real.arccos (1 / 3)

/-- Definitional unfolding of `exampleOneAngle`. -/
theorem exampleOneAngle_def : exampleOneAngle = Real.arccos (1 / 3) := by
  rfl

/-- $\cos \theta_1 = 1 / 3$. -/
@[simp]
theorem cos_exampleOneAngle : Real.cos exampleOneAngle = 1 / 3 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- $\sin \theta_1 = 2\sqrt{2} / 3$. -/
@[simp]
theorem sin_exampleOneAngle : Real.sin exampleOneAngle = 2 * Real.sqrt 2 / 3 := by
  rw [exampleOneAngle_def, Real.sin_arccos]
  have h1 : (1 : ℝ) - (1 / 3) ^ 2 = (2 / 3) ^ 2 * 2 := by norm_num
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- $\tan \theta_1 = 2\sqrt{2}$. -/
@[simp]
theorem tan_exampleOneAngle : Real.tan exampleOneAngle = 2 * Real.sqrt 2 := by
  rw [Real.tan_eq_sin_div_cos, sin_exampleOneAngle, cos_exampleOneAngle]
  ring

/-- $\sec \theta_1 = 3$. -/
theorem inv_cos_exampleOneAngle : (Real.cos exampleOneAngle)⁻¹ = 3 := by
  rw [cos_exampleOneAngle]
  norm_num

/-- The explicit conical rectifying slant helix of Example 1 ($c_1 = 1, c_2 = 0,
\theta_1 = \arccos(1/3)$). -/
noncomputable def exampleOneCurve (s : ℝ) : ℝ³ :=
  rectifyingSlantHelixCurve 1 0 exampleOneAngle s

/-- Definitional unfolding of `exampleOneCurve`. -/
theorem exampleOneCurve_def (s : ℝ) :
    exampleOneCurve s = rectifyingSlantHelixCurve 1 0 exampleOneAngle s := by
  rfl

/-- Coordinate formula for `exampleOneCurve` from Example 1:
$$\alpha(s) = \left(-\frac{1}{3}\sqrt{s^2 + 1}\cos(3\arctan s),\
  -\frac{1}{3}\sqrt{s^2 + 1}\sin(3\arctan s),\
  \frac{2\sqrt{2}}{3}\sqrt{s^2 + 1}\right).$$ -/
theorem exampleOneCurve_eq (s : ℝ) :
    exampleOneCurve s = toLp 2 ![
      -(1 / 3) * Real.sqrt (s ^ 2 + 1) * Real.cos (3 * Real.arctan s),
      -(1 / 3) * Real.sqrt (s ^ 2 + 1) * Real.sin (3 * Real.arctan s),
      (2 * Real.sqrt 2 / 3) * Real.sqrt (s ^ 2 + 1)] := by
  ext i
  fin_cases i <;>
    simp [exampleOneCurve_def, rectifyingSlantHelixCurve_def, add_comm] <;>
    ring

/-- Frenet curvature of `exampleOneCurve` from Example 1:
$$\kappa(s) = \frac{2\sqrt{2}}{(s^2 + 1)^{3/2}}.$$ -/
theorem frenetCurvature_exampleOneCurve (s : ℝ) :
    frenetCurvature exampleOneCurve s = 2 * Real.sqrt 2 / (s ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
  have heq : exampleOneCurve = rectifyingSlantHelixCurve 1 0 exampleOneAngle := rfl
  rw [heq, frenetCurvature_rectifyingSlantHelixCurve one_ne_zero (by simp)]
  simp only [one_mul, add_zero, tan_exampleOneAngle]
  rw [abs_of_pos (by positivity)]

/-- Frenet torsion of `exampleOneCurve` from Example 1:
$$\tau(s) = \frac{2\sqrt{2} s}{(s^2 + 1)^{3/2}}.$$ -/
theorem frenetTorsion_exampleOneCurve (s : ℝ) :
    frenetTorsion exampleOneCurve s = 2 * Real.sqrt 2 * s / (s ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
  have heq : exampleOneCurve = rectifyingSlantHelixCurve 1 0 exampleOneAngle := rfl
  rw [heq, frenetTorsion_rectifyingSlantHelixCurve one_ne_zero (by simp) (by simp)]
  simp only [one_mul, add_zero, tan_exampleOneAngle]

/-- `exampleOneCurve` lies on the cone $8(x^2 + y^2) = z^2$. -/
theorem exampleOneCurve_lies_on_cone (s : ℝ) :
    8 * ((exampleOneCurve s).ofLp 0 ^ 2 + (exampleOneCurve s).ofLp 1 ^ 2) =
      (exampleOneCurve s).ofLp 2 ^ 2 := by
  have hcone := rectifyingSlantHelixCurve_lies_on_cone (c₁ := 1) (c₂ := 0)
    (θ := exampleOneAngle) one_ne_zero (by simp) s
  have htan8 : Real.tan exampleOneAngle ^ 2 = 8 := by
    rw [tan_exampleOneAngle]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [htan8] at hcone
  exact hcone

/-- `exampleOneCurve` is a unit-speed rectifying slant helix on every parameter set
$I \subseteq \mathbb{R}$. -/
theorem isRectifyingSlantHelixOn_exampleOneCurve (I : Set ℝ) :
    (∀ s ∈ I, ‖deriv exampleOneCurve s‖ = 1) ∧ IsRectifyingSlantHelixOn exampleOneCurve I := by
  have h := isRectifyingSlantHelixOn_rectifyingSlantHelixCurve (c₁ := 1) (c₂ := 0)
    (θ := exampleOneAngle) one_ne_zero (by simp) (by simp) I
  exact ⟨h.1, h.2.1⟩

/-! ### Example 2: $c_1 = 1 / 2$, $c_2 = -1 / 5$, $\cos \theta = 1 / 10$ -/

/-- The slant angle $\theta_2 = \arccos(1/10)$ of Example 2. -/
noncomputable def exampleTwoAngle : ℝ :=
  Real.arccos (1 / 10)

/-- Definitional unfolding of `exampleTwoAngle`. -/
theorem exampleTwoAngle_def : exampleTwoAngle = Real.arccos (1 / 10) := by
  rfl

/-- $\cos \theta_2 = 1 / 10$. -/
@[simp]
theorem cos_exampleTwoAngle : Real.cos exampleTwoAngle = 1 / 10 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- $\sin \theta_2 = 3\sqrt{11} / 10$. -/
@[simp]
theorem sin_exampleTwoAngle : Real.sin exampleTwoAngle = 3 * Real.sqrt 11 / 10 := by
  rw [exampleTwoAngle_def, Real.sin_arccos]
  have h1 : (1 : ℝ) - (1 / 10) ^ 2 = (3 / 10) ^ 2 * 11 := by norm_num
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- $\tan \theta_2 = 3\sqrt{11}$. -/
@[simp]
theorem tan_exampleTwoAngle : Real.tan exampleTwoAngle = 3 * Real.sqrt 11 := by
  rw [Real.tan_eq_sin_div_cos, sin_exampleTwoAngle, cos_exampleTwoAngle]
  ring

/-- $\tan^2 \theta_2 = 99$. -/
theorem tan_sq_exampleTwoAngle : Real.tan exampleTwoAngle ^ 2 = 99 := by
  rw [tan_exampleTwoAngle]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)]

/-- $\sec \theta_2 = 10$. -/
theorem inv_cos_exampleTwoAngle : (Real.cos exampleTwoAngle)⁻¹ = 10 := by
  rw [cos_exampleTwoAngle]
  norm_num

/-- The explicit conical rectifying slant helix of Example 2 ($c_1 = 1/2, c_2 = -1/5,
\theta_2 = \arccos(1/10)$). -/
noncomputable def exampleTwoCurve (s : ℝ) : ℝ³ :=
  rectifyingSlantHelixCurve (1 / 2) (-1 / 5) exampleTwoAngle s

/-- Definitional unfolding of `exampleTwoCurve`. -/
theorem exampleTwoCurve_def (s : ℝ) :
    exampleTwoCurve s = rectifyingSlantHelixCurve (1 / 2) (-1 / 5) exampleTwoAngle s := by
  rfl

/-- Coordinate formula for `exampleTwoCurve` from Example 2 (with the third component adjusted from
the printed $3\sqrt{11}/5$ inside the $1/5$ factor to $3\sqrt{11}$):
$$\beta(s) = \frac{1}{5}\sqrt{\left(\frac{s}{2} - \frac{1}{5}\right)^2 + 1}
  \left(-\cos\!\left(10\arctan\!\left(\frac{s}{2} - \frac{1}{5}\right)\right),\
  -\sin\!\left(10\arctan\!\left(\frac{s}{2} - \frac{1}{5}\right)\right),\
  3\sqrt{11}\right).$$ -/
theorem exampleTwoCurve_eq (s : ℝ) :
    exampleTwoCurve s =
      ((1 / 5 : ℝ) * Real.sqrt ((s / 2 - 1 / 5) ^ 2 + 1)) •
        (toLp 2 ![
          -Real.cos (10 * Real.arctan (s / 2 - 1 / 5)),
          -Real.sin (10 * Real.arctan (s / 2 - 1 / 5)),
          3 * Real.sqrt 11] : ℝ³) := by
  have harg : (1 / 2 : ℝ) * s + (-1 / 5) = s / 2 - 1 / 5 := by ring
  have h1 : 1 + (s / 2 - 1 / 5) ^ 2 = (s / 2 - 1 / 5) ^ 2 + 1 := add_comm _ _
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul,
      exampleTwoCurve_def, rectifyingSlantHelixCurve_def, cos_exampleTwoAngle, inv_div, div_one]
    rw [harg, h1]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply,
      smul_eq_mul, exampleTwoCurve_def, rectifyingSlantHelixCurve_def, cos_exampleTwoAngle, inv_div,
      div_one]
    rw [harg, h1]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul,
      exampleTwoCurve_def, rectifyingSlantHelixCurve_def, sin_exampleTwoAngle]
    rw [harg, h1]
    ring

private lemma exampleTwo_denom_rpow (s : ℝ) :
    (((1 / 2 : ℝ) * s + (-1 / 5)) ^ 2 + 1) ^ ((3 : ℝ) / 2) =
      (5 * s * (5 * s - 4) + 104) ^ ((3 : ℝ) / 2) / 1000 := by
  have hquad : ((1 / 2 : ℝ) * s + (-1 / 5)) ^ 2 + 1 =
      (5 * s * (5 * s - 4) + 104) * (1 / 100 : ℝ) := by ring
  have hpos : 0 ≤ 5 * s * (5 * s - 4) + 104 := by nlinarith [sq_nonneg (5 * s - 2)]
  rw [hquad, Real.mul_rpow hpos (by norm_num)]
  have h100 : ((1 / 100 : ℝ)) ^ ((3 : ℝ) / 2) = 1 / 1000 := by
    have h1 : (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [h1, ← Real.rpow_natCast (1 / 10 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h100]
  ring

/-- Frenet curvature of `exampleTwoCurve` from Example 2:
$$\kappa(s) = \frac{1500\sqrt{11}}{(5s(5s - 4) + 104)^{3/2}}.$$ -/
theorem frenetCurvature_exampleTwoCurve (s : ℝ) :
    frenetCurvature exampleTwoCurve s =
      1500 * Real.sqrt 11 / (5 * s * (5 * s - 4) + 104) ^ ((3 : ℝ) / 2) := by
  have heq : exampleTwoCurve = rectifyingSlantHelixCurve (1 / 2) (-1 / 5) exampleTwoAngle := rfl
  rw [heq, frenetCurvature_rectifyingSlantHelixCurve (by norm_num) (by simp),
    exampleTwo_denom_rpow]
  simp only [tan_exampleTwoAngle]
  rw [abs_of_pos (by positivity)]
  ring

/-- Frenet torsion of `exampleTwoCurve` from Example 2:
$$\tau(s) = \frac{150\sqrt{11}(5s - 2)}{(5s(5s - 4) + 104)^{3/2}}.$$ -/
theorem frenetTorsion_exampleTwoCurve (s : ℝ) :
    frenetTorsion exampleTwoCurve s =
      150 * Real.sqrt 11 * (5 * s - 2) / (5 * s * (5 * s - 4) + 104) ^ ((3 : ℝ) / 2) := by
  have heq : exampleTwoCurve = rectifyingSlantHelixCurve (1 / 2) (-1 / 5) exampleTwoAngle := rfl
  rw [heq, frenetTorsion_rectifyingSlantHelixCurve (by norm_num) (by simp) (by simp),
    exampleTwo_denom_rpow]
  simp only [tan_exampleTwoAngle]
  ring

/-- `exampleTwoCurve` lies on the cone $99(x^2 + y^2) = z^2$. -/
theorem exampleTwoCurve_lies_on_cone (s : ℝ) :
    99 * ((exampleTwoCurve s).ofLp 0 ^ 2 + (exampleTwoCurve s).ofLp 1 ^ 2) =
      (exampleTwoCurve s).ofLp 2 ^ 2 := by
  have hcone := rectifyingSlantHelixCurve_lies_on_cone (c₁ := 1 / 2) (c₂ := -1 / 5)
    (θ := exampleTwoAngle) (by norm_num) (by simp) s
  rw [tan_sq_exampleTwoAngle] at hcone
  exact hcone

/-- `exampleTwoCurve` is a unit-speed rectifying slant helix on every parameter set
$I \subseteq \mathbb{R}$. -/
theorem isRectifyingSlantHelixOn_exampleTwoCurve (I : Set ℝ) :
    (∀ s ∈ I, ‖deriv exampleTwoCurve s‖ = 1) ∧ IsRectifyingSlantHelixOn exampleTwoCurve I := by
  have h := isRectifyingSlantHelixOn_rectifyingSlantHelixCurve (c₁ := 1 / 2) (c₂ := -1 / 5)
    (θ := exampleTwoAngle) (by norm_num) (by simp) (by simp) I
  exact ⟨h.1, h.2.1⟩

/-! ### Witnesses for Formalization Notes (`arXiv:1602.03413v2`) -/

/-- **Theorem 3 translation witness**: translating `exampleOneCurve` by $e_3$ produces a
smooth unit-speed slant helix $\tilde{\alpha}$ on $(0, 1)$ satisfying the curvature and torsion
equations of Theorem 3 ($c_1 = 1, c_2 = 0, c_3 = 2\sqrt{2}$), yet
$\langle \tilde{\alpha}(s), N_{\tilde{\alpha}}(s) \rangle = 1/3 \neq 0$, so $\tilde{\alpha}$ does
not lie in its rectifying plane. -/
theorem erratum_theorem3_translation_counterexample :
    let γ : ℝ → ℝ³ := fun s ↦ exampleOneCurve s + toLp 2 ![0, 0, 1]
    (∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv γ s‖ = 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1,
      frenetCurvature γ s = 2 * Real.sqrt 2 / (1 + (1 * s + 0) ^ 2) ^ ((3 : ℝ) / 2)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1,
      frenetTorsion γ s =
        2 * Real.sqrt 2 * (1 * s + 0) / (1 + (1 * s + 0) ^ 2) ^ ((3 : ℝ) / 2)) ∧
    IsSlantHelixOn γ (Ioo (0 : ℝ) 1) ∧
    ¬ IsRectifyingPlaneCurveOn γ (Ioo (0 : ℝ) 1) := by
  intro γ
  have hα_c2 : ContDiff ℝ 2 exampleOneCurve :=
    contDiff_rectifyingSlantHelixCurve 1 0 exampleOneAngle
  have hα_c3 : ContDiff ℝ 3 exampleOneCurve :=
    contDiff_rectifyingSlantHelixCurve 1 0 exampleOneAngle
  have hunit : ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv γ s‖ = 1 := by
    intro s _
    have hd0 := hasDerivAt_rectifyingSlantHelixCurve (c₁ := 1) (c₂ := 0) (θ := exampleOneAngle)
      one_ne_zero (by simp) s
    have hd1 : HasDerivAt γ (rectifyingSlantHelixVelocity 1 0 exampleOneAngle s) s :=
      hd0.add_const (toLp 2 ![0, 0, 1] : ℝ³)
    rw [hd1.deriv, ← hd0.deriv]
    exact norm_deriv_rectifyingSlantHelixCurve one_ne_zero (by simp) s
  have hκ : ∀ s ∈ Ioo (0 : ℝ) 1,
      frenetCurvature γ s = 2 * Real.sqrt 2 / (1 + (1 * s + 0) ^ 2) ^ ((3 : ℝ) / 2) := by
    intro s _
    have hk := frenetCurvature_rigidMotion (LinearIsometryEquiv.refl ℝ ℝ³).toLinearIsometry
      (toLp 2 ![0, 0, 1] : ℝ³) (hα_c2.contDiffAt (x := s))
    change frenetCurvature γ s = frenetCurvature exampleOneCurve s at hk
    rw [hk, frenetCurvature_exampleOneCurve]
    ring_nf
  have hτ : ∀ s ∈ Ioo (0 : ℝ) 1,
      frenetTorsion γ s =
        2 * Real.sqrt 2 * (1 * s + 0) / (1 + (1 * s + 0) ^ 2) ^ ((3 : ℝ) / 2) := by
    intro s _
    have hreg : deriv exampleOneCurve s ≠ 0 := by
      intro h0
      have hn : ‖deriv exampleOneCurve s‖ = 1 :=
        norm_deriv_rectifyingSlantHelixCurve one_ne_zero (by simp) s
      simp [h0] at hn
    have hκ_pos : 0 < frenetCurvature exampleOneCurve s := by
      rw [frenetCurvature_exampleOneCurve]
      positivity
    have hacc : curveNormalAccel exampleOneCurve s ≠ 0 :=
      (frenetCurvature_pos_iff.mp hκ_pos).2
    have hdet : (LinearIsometryEquiv.refl ℝ ℝ³).toLinearMap.det = 1 := by simp
    have ht := frenetTorsion_rigidMotion_of_det_one hdet
      (toLp 2 ![0, 0, 1] : ℝ³) (hα_c3.contDiffAt (x := s)) hreg hacc
    change frenetTorsion γ s = frenetTorsion exampleOneCurve s at ht
    rw [ht, frenetTorsion_exampleOneCurve]
    ring_nf
  have h_ex1 := isRectifyingSlantHelixOn_iff.mp
    (isRectifyingSlantHelixOn_exampleOneCurve (Ioo (0 : ℝ) 1)).2
  have hslant : IsSlantHelixOn γ (Ioo (0 : ℝ) 1) :=
    h_ex1.1.add_const_of_isOpen isOpen_Ioo hα_c2.contDiffOn (toLp 2 ![0, 0, 1] : ℝ³)
  have hnot_rect : ¬ IsRectifyingPlaneCurveOn γ (Ioo (0 : ℝ) 1) := by
    intro hrect
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hinner0 := (isRectifyingPlaneCurveOn_iff.mp hrect) (1 / 2) hmem
    have hN : principalNormal γ (1 / 2) = principalNormal exampleOneCurve (1 / 2) :=
      principalNormal_rigidMotion (LinearIsometryEquiv.refl ℝ ℝ³).toLinearIsometry
        (toLp 2 ![0, 0, 1] : ℝ³) (hα_c2.contDiffAt (x := (1 / 2 : ℝ)))
    have hrect1 := (isRectifyingPlaneCurveOn_iff.mp h_ex1.2) (1 / 2) hmem
    rw [hN, inner_add_left, hrect1, zero_add] at hinner0
    have hN1 : principalNormal exampleOneCurve (1 / 2) =
        explicitSlantHelixNormal 1 0 exampleOneAngle (1 / 2) := by
      have heq_curve : exampleOneCurve = rectifyingSlantHelixCurve 1 0 exampleOneAngle := rfl
      rw [principalNormal_def, curveNormalAccel_of_unitSpeed
        (hα_c2.contDiffAt (x := (1 / 2 : ℝ)))
        (Filter.Eventually.of_forall
          (norm_deriv_rectifyingSlantHelixCurve one_ne_zero (by simp))),
        heq_curve,
        (hasDerivAt_second_rectifyingSlantHelixCurve (c₁ := 1) (c₂ := 0)
          (θ := exampleOneAngle) one_ne_zero (by simp) (1 / 2)).deriv,
        norm_smul, norm_explicitSlantHelixNormal, mul_one, Real.norm_eq_abs, smul_smul]
      have hpos_val : 0 < 1 * Real.tan exampleOneAngle /
          (1 + (1 * (1 / 2 : ℝ) + 0) ^ 2) ^ ((3 : ℝ) / 2) := by
        rw [tan_exampleOneAngle]
        positivity
      rw [abs_of_pos hpos_val, inv_mul_cancel₀ hpos_val.ne', one_smul]
    rw [hN1, real_inner_comm, inner_explicitSlantHelixNormal_e3, cos_exampleOneAngle] at hinner0
    norm_num at hinner0
  exact ⟨hunit, hκ, hτ, hslant, hnot_rect⟩

/-- **Lemma 1 signed-torsion witness**: when $c_1 = -1$, $c_2 = 0$, and
$\theta = \arccos(1/3)$, the actual Frenet torsion at $s = 1$ is $+1$, whereas the unsigned
$|c_1 \tan \theta|$ display evaluates to $-1$. -/
theorem erratum_lemma1_torsion_sign_counterexample :
    frenetTorsion (rectifyingSlantHelixCurve (-1) 0 exampleOneAngle) 1 = 1 ∧
    |(-1 : ℝ) * Real.tan exampleOneAngle| * ((-1 : ℝ) * 1 + 0) /
      (((-1 : ℝ) * 1 + 0) ^ 2 + 1) ^ ((3 : ℝ) / 2) = -1 := by
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have hneg : (-1 : ℝ) * Real.tan exampleOneAngle < 0 := by
    rw [tan_exampleOneAngle]
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  constructor
  · rw [frenetTorsion_rectifyingSlantHelixCurve (by norm_num) (by simp) (by simp)]
    simp only [tan_exampleOneAngle]
    norm_num [h2]
  · rw [abs_of_neg hneg]
    simp only [tan_exampleOneAngle]
    norm_num [h2]

/-- **Example 2 third-coordinate witness**: evaluating the printed Example 2 display at
$s = 2/5$ yields $(-1/5, 0, 3\sqrt{11}/25)$, which does not satisfy the cone equation
$99(x^2 + y^2) = z^2$ ($99/25 \neq 99/625$). -/
theorem erratum_example2_third_coord_counterexample :
    let p_raw : ℝ³ :=
      ((1 / 5 : ℝ) * Real.sqrt (((2 / 5 : ℝ) / 2 - 1 / 5) ^ 2 + 1)) •
        (toLp 2 ![
          -Real.cos (10 * Real.arctan ((2 / 5 : ℝ) / 2 - 1 / 5)),
          -Real.sin (10 * Real.arctan ((2 / 5 : ℝ) / 2 - 1 / 5)),
          3 * Real.sqrt 11 / 5] : ℝ³)
    99 * (p_raw.ofLp 0 ^ 2 + p_raw.ofLp 1 ^ 2) ≠ p_raw.ofLp 2 ^ 2 := by
  intro p_raw
  have harg0 : (2 / 5 : ℝ) / 2 - 1 / 5 = 0 := by norm_num
  have h0 : p_raw.ofLp 0 = -1 / 5 := by
    dsimp [p_raw]
    rw [harg0]
    simp
    norm_num
  have h1 : p_raw.ofLp 1 = 0 := by
    dsimp [p_raw]
    rw [harg0]
    simp
  have h2 : p_raw.ofLp 2 = 3 * Real.sqrt 11 / 25 := by
    dsimp [p_raw]
    rw [harg0]
    simp
    ring
  rw [h0, h1, h2]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)]

end Papers.arxiv_1602_03413
