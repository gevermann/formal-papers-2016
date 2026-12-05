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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1602_03413.RectifyingSlantHelix

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Family of Rectifying Slant Helices on Cones

This module formalizes the explicit integration and Lemma 1 of Section 3
(`Rectifying Slant Helices in E^3`) of Altunkaya, Aksoyak, Kula, and Aytekin,
*On rectifying slant helices in Euclidean 3-space* (`arXiv:1602.03413v2`), on the canonical
Frenet–Serret apparatus of `EuclideanSpace ℝ (Fin 3)`:

1. **Explicit ODE solution** (`explicitSlantHelixODECoeff`,
   `hasDerivAt_second_explicitSlantHelixODECoeff`): the planar curve
   $$v(s) = \Bigl(-\sqrt{1 + (c_1 s + c_2)^2} \sin\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\
     \sqrt{1 + (c_1 s + c_2)^2} \cos\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\ 0\Bigr)$$
   solves the second-order linear vector ODE $v''(s) + \frac{(c_1 \tan \theta)^2}{(1 + (c_1 s +
   c_2)^2)^2} v(s) = 0$.
2. **Principal normal and double integration** (`explicitSlantHelixNormal`,
   `hasDerivAt_explicitSlantHelixNormal`, `rectifyingSlantHelixCurve`,
   `hasDerivAt_second_rectifyingSlantHelixCurve`): integrating $n'(s) = \kappa(s) v(s)$ gives
   $$n(s) = \Bigl(\sin\theta \cos\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\
     \sin\theta \sin\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\ \cos\theta\Bigr),$$
   and integrating $\alpha''(s) = \kappa(s) n(s)$ twice yields the explicit position vector
   $$\alpha(s) = -\frac{\sqrt{1 + (c_1 s + c_2)^2}}{c_1} \Bigl(
     \cos\theta \cos\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\
     \cos\theta \sin\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\ -\sin\theta\Bigr).$$
3. **Conical family characterization (Lemma 1)** (`rectifyingSlantHelixCurve_lies_on_cone`,
   `frenetCurvature_rectifyingSlantHelixCurve`, `frenetTorsion_rectifyingSlantHelixCurve`,
   `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve`,
   `isRectifyingSlantHelixOn_rectifyingSlantHelixCurve`): for $c_1 \neq 0$, $c_2 \in \mathbb{R}$,
   $\cos \theta \neq 0$, and $\sin \theta \neq 0$, $\alpha$ is a unit-speed rectifying slant
   helix lying on the cone $\tan^2(\theta)(x^2 + y^2) = z^2$.

## Main declarations

- `Papers.arxiv_1602_03413.explicitSlantHelixODECoeff`,
  `Papers.arxiv_1602_03413.hasDerivAt_second_explicitSlantHelixODECoeff`: explicit solution $v(s)$
  to the second-order ODE of Theorem 5.
- `Papers.arxiv_1602_03413.explicitSlantHelixNormal`,
  `Papers.arxiv_1602_03413.hasDerivAt_explicitSlantHelixNormal`: unit principal normal template
  $n(s)$ obtained by integrating $\kappa(s) v(s)$.
- `Papers.arxiv_1602_03413.rectifyingSlantHelixCurve`: explicit family $\alpha(s)$ of conical
  rectifying slant helices.
- `Papers.arxiv_1602_03413.rectifyingSlantHelixCurve_lies_on_cone`,
  `Papers.arxiv_1602_03413.frenetCurvature_rectifyingSlantHelixCurve`,
  `Papers.arxiv_1602_03413.frenetTorsion_rectifyingSlantHelixCurve`,
  `Papers.arxiv_1602_03413.isRectifyingSlantHelixOn_rectifyingSlantHelixCurve`: Lemma 1 proving
  that $\alpha(s)$ is a unit-speed rectifying slant helix on the cone $\tan^2(\theta)(x^2 + y^2)
  = z^2$.

## Source correspondence

- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:243-251`:
  `explicitSlantHelixODECoeff`, `hasDerivAt_second_explicitSlantHelixODECoeff`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:252-279`:
  `explicitSlantHelixNormal`, `hasDerivAt_explicitSlantHelixNormal`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:280-303`:
  `rectifyingSlantHelixCurve`, `hasDerivAt_second_rectifyingSlantHelixCurve`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:307-345` (Lemma 1):
  `rectifyingSlantHelixCurve_lies_on_cone`, `frenetCurvature_rectifyingSlantHelixCurve`,
  `frenetTorsion_rectifyingSlantHelixCurve`,
  `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve`,
  `isRectifyingSlantHelixOn_rectifyingSlantHelixCurve`.

## Formalization notes

- Lemma 1 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:307-320`): under Section 2's
  standing regularity assumption $t'(s) \neq 0$
  (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:81`), the formalization explicitly
  includes $\sin \theta \neq 0$ (excluding the degenerate straight-line values $\theta = k\pi$
  where $\kappa_\alpha = 0$) in `frenetTorsion_rectifyingSlantHelixCurve`,
  `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve`, and
  `isRectifyingSlantHelixOn_rectifyingSlantHelixCurve`.
- Proof of Lemma 1 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:327-339`):
  `frenetTorsion_rectifyingSlantHelixCurve` establishes the signed torsion factor
  $(c_1 \tan \theta)$ in place of $|c_1 \tan \theta|$, so
  `normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve` obtains
  $\sigma_\alpha(s) = \cot \theta$ unconditionally for all $c_1 \neq 0$, $\cos \theta \neq 0$,
  and $\sin \theta \neq 0$ (with $\tau_\alpha/\kappa_\alpha = \mathrm{sgn}(c_1 \tan \theta)
  (c_1 s + c_2)$).
-/

public section

open Set WithLp InnerProductGeometry Matrix
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_1602_03413

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Phase Function and Elementary Derivative Helpers -/

private noncomputable def slantPhase (c₁ c₂ θ s : ℝ) : ℝ :=
  (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)

private lemma contDiff_slantPhase (c₁ c₂ θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (slantPhase c₁ c₂ θ) := by
  unfold slantPhase
  exact contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const))

private lemma hasDerivAt_slantPhase (c₁ c₂ θ s : ℝ) :
    HasDerivAt (slantPhase c₁ c₂ θ)
      (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2)) s := by
  unfold slantPhase
  have hf : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) c₁ s := by
    simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
  have ha := hf.arctan.const_mul (Real.cos θ)⁻¹
  refine ha.congr_deriv ?_
  ring

private lemma contDiff_sqrt_one_add_aff_sq (c₁ c₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ Real.sqrt (1 + (c₁ * s + c₂) ^ 2)) := by
  refine ContDiff.sqrt ?_ (fun s ↦ by positivity)
  exact contDiff_const.add (((contDiff_const.mul contDiff_id).add contDiff_const).pow 2)

private lemma hasDerivAt_sqrt_one_add_aff_sq (c₁ c₂ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + (c₁ * t + c₂) ^ 2))
      (c₁ * (c₁ * s + c₂) / Real.sqrt (1 + (c₁ * s + c₂) ^ 2)) s := by
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hf : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) c₁ s := by
    simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (c₁ * t + c₂) ^ 2) (2 * (c₁ * s + c₂) * c₁) s := by
    simpa [mul_assoc] using (hf.pow 2).const_add (1 : ℝ)
  refine (h1.sqrt hpos.ne').congr_deriv ?_
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp [hrt]

private lemma hasDerivAt_sqrt_mul_cos_slantPhase (c₁ c₂ θ s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (1 + (c₁ * t + c₂) ^ 2) * Real.cos (slantPhase c₁ c₂ θ t))
      (c₁ * ((c₁ * s + c₂) * Real.cos (slantPhase c₁ c₂ θ s) -
        (Real.cos θ)⁻¹ * Real.sin (slantPhase c₁ c₂ θ s)) /
        Real.sqrt (1 + (c₁ * s + c₂) ^ 2)) s := by
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2 = 1 + (c₁ * s + c₂) ^ 2 :=
    Real.sq_sqrt hpos.le
  have h1 := hasDerivAt_sqrt_one_add_aff_sq c₁ c₂ s
  have h2 := (hasDerivAt_slantPhase c₁ c₂ θ s).cos
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hrt]
  rw [hsq]
  ring

private lemma hasDerivAt_sqrt_mul_sin_slantPhase (c₁ c₂ θ s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (1 + (c₁ * t + c₂) ^ 2) * Real.sin (slantPhase c₁ c₂ θ t))
      (c₁ * ((c₁ * s + c₂) * Real.sin (slantPhase c₁ c₂ θ s) +
        (Real.cos θ)⁻¹ * Real.cos (slantPhase c₁ c₂ θ s)) /
        Real.sqrt (1 + (c₁ * s + c₂) ^ 2)) s := by
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2 = 1 + (c₁ * s + c₂) ^ 2 :=
    Real.sq_sqrt hpos.le
  have h1 := hasDerivAt_sqrt_one_add_aff_sq c₁ c₂ s
  have h2 := (hasDerivAt_slantPhase c₁ c₂ θ s).sin
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hrt]
  rw [hsq]
  ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³))
      (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-! ### Explicit Solution to the Second-Order ODE -/

/-- The explicit planar solution
$$v(s) = \Bigl(-\sqrt{1 + (c_1 s + c_2)^2} \sin\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\
  \sqrt{1 + (c_1 s + c_2)^2} \cos\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\ 0\Bigr)$$
to the second-order linear vector ODE of Theorem 5. -/
noncomputable def explicitSlantHelixODECoeff (c₁ c₂ θ s : ℝ) : ℝ³ :=
  toLp 2 ![
    -Real.sqrt (1 + (c₁ * s + c₂) ^ 2) *
      Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
    Real.sqrt (1 + (c₁ * s + c₂) ^ 2) *
      Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
    0]

/-- Definitional unfolding of `explicitSlantHelixODECoeff`. -/
lemma explicitSlantHelixODECoeff_def (c₁ c₂ θ s : ℝ) :
    explicitSlantHelixODECoeff c₁ c₂ θ s =
      toLp 2 ![
        -Real.sqrt (1 + (c₁ * s + c₂) ^ 2) *
          Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
        Real.sqrt (1 + (c₁ * s + c₂) ^ 2) *
          Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
        0] := by
  rfl

/-- First coordinate of `explicitSlantHelixODECoeff`. -/
@[simp, grind =]
lemma explicitSlantHelixODECoeff_apply_zero (c₁ c₂ θ s : ℝ) :
    (explicitSlantHelixODECoeff c₁ c₂ θ s).ofLp 0 =
      -Real.sqrt (1 + (c₁ * s + c₂) ^ 2) *
        Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)) := by
  rfl

/-- Second coordinate of `explicitSlantHelixODECoeff`. -/
@[simp, grind =]
lemma explicitSlantHelixODECoeff_apply_one (c₁ c₂ θ s : ℝ) :
    (explicitSlantHelixODECoeff c₁ c₂ θ s).ofLp 1 =
      Real.sqrt (1 + (c₁ * s + c₂) ^ 2) *
        Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)) := by
  rfl

/-- Third coordinate of `explicitSlantHelixODECoeff`. -/
@[simp, grind =]
lemma explicitSlantHelixODECoeff_apply_two (c₁ c₂ θ s : ℝ) :
    (explicitSlantHelixODECoeff c₁ c₂ θ s).ofLp 2 = 0 := by
  rfl

/-- For $\cos \theta \neq 0$, `explicitSlantHelixODECoeff` is twice differentiable everywhere and
solves the linear second-order vector ODE
$$v''(s) + \frac{(c_1 \tan \theta)^2}{(1 + (c_1 s + c_2)^2)^2} v(s) = 0$$
for all $s \in \mathbb{R}$. -/
theorem hasDerivAt_second_explicitSlantHelixODECoeff {c₁ c₂ θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (s : ℝ) :
    HasDerivAt (explicitSlantHelixODECoeff c₁ c₂ θ)
      (deriv (explicitSlantHelixODECoeff c₁ c₂ θ) s) s ∧
    HasDerivAt (deriv (explicitSlantHelixODECoeff c₁ c₂ θ))
      (-((c₁ * Real.tan θ) ^ 2 / (1 + (c₁ * s + c₂) ^ 2) ^ 2) •
        explicitSlantHelixODECoeff c₁ c₂ θ s) s := by
  let v1 : ℝ → ℝ := fun t ↦
    -(c₁ * ((c₁ * t + c₂) * Real.sin (slantPhase c₁ c₂ θ t) +
      (Real.cos θ)⁻¹ * Real.cos (slantPhase c₁ c₂ θ t)) /
      Real.sqrt (1 + (c₁ * t + c₂) ^ 2))
  let v2 : ℝ → ℝ := fun t ↦
    c₁ * ((c₁ * t + c₂) * Real.cos (slantPhase c₁ c₂ θ t) -
      (Real.cos θ)⁻¹ * Real.sin (slantPhase c₁ c₂ θ t)) /
      Real.sqrt (1 + (c₁ * t + c₂) ^ 2)
  have hv_has : ∀ t : ℝ,
      HasDerivAt (explicitSlantHelixODECoeff c₁ c₂ θ) (toLp 2 ![v1 t, v2 t, 0]) t := by
    intro t
    have h0_raw : HasDerivAt
        (fun r : ℝ ↦ -(Real.sqrt (1 + (c₁ * r + c₂) ^ 2) * Real.sin (slantPhase c₁ c₂ θ r)))
        (-(c₁ * ((c₁ * t + c₂) * Real.sin (slantPhase c₁ c₂ θ t) +
          (Real.cos θ)⁻¹ * Real.cos (slantPhase c₁ c₂ θ t)) /
          Real.sqrt (1 + (c₁ * t + c₂) ^ 2))) t :=
      (hasDerivAt_sqrt_mul_sin_slantPhase c₁ c₂ θ t).neg
    have h0 : HasDerivAt
        (fun r : ℝ ↦ -Real.sqrt (1 + (c₁ * r + c₂) ^ 2) * Real.sin (slantPhase c₁ c₂ θ r))
        (v1 t) t := by
      have hfn :
          (fun r : ℝ ↦ -(Real.sqrt (1 + (c₁ * r + c₂) ^ 2) * Real.sin (slantPhase c₁ c₂ θ r))) =
            fun r : ℝ ↦ -Real.sqrt (1 + (c₁ * r + c₂) ^ 2) * Real.sin (slantPhase c₁ c₂ θ r) :=
        funext fun r ↦ (neg_mul _ _).symm
      rw [hfn] at h0_raw
      exact h0_raw
    have h1 : HasDerivAt
        (fun r : ℝ ↦ Real.sqrt (1 + (c₁ * r + c₂) ^ 2) * Real.cos (slantPhase c₁ c₂ θ r))
        (v2 t) t := hasDerivAt_sqrt_mul_cos_slantPhase c₁ c₂ θ t
    have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    exact hasDerivAt_vec3 h0 h1 h2
  refine ⟨(hv_has s).differentiableAt.hasDerivAt, ?_⟩
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2 = 1 + (c₁ * s + c₂) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hf : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) c₁ s := by
    simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
  have hφ := hasDerivAt_slantPhase c₁ c₂ θ s
  have hrt_d := hasDerivAt_sqrt_one_add_aff_sq c₁ c₂ s
  have hnum1 : HasDerivAt
      (fun t : ℝ ↦ -(c₁ * ((c₁ * t + c₂) * Real.sin (slantPhase c₁ c₂ θ t) +
        (Real.cos θ)⁻¹ * Real.cos (slantPhase c₁ c₂ θ t))))
      (-(c₁ * (c₁ * Real.sin (slantPhase c₁ c₂ θ s) +
        (c₁ * s + c₂) * (Real.cos (slantPhase c₁ c₂ θ s) *
          (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2))) +
        (Real.cos θ)⁻¹ * (-Real.sin (slantPhase c₁ c₂ θ s) *
          (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2)))))) s :=
    (((hf.mul hφ.sin).add (hφ.cos.const_mul (Real.cos θ)⁻¹)).const_mul c₁).neg
  have hnum2 : HasDerivAt
      (fun t : ℝ ↦ c₁ * ((c₁ * t + c₂) * Real.cos (slantPhase c₁ c₂ θ t) -
        (Real.cos θ)⁻¹ * Real.sin (slantPhase c₁ c₂ θ t)))
      (c₁ * (c₁ * Real.cos (slantPhase c₁ c₂ θ s) +
        (c₁ * s + c₂) * (-Real.sin (slantPhase c₁ c₂ θ s) *
          (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2))) -
        (Real.cos θ)⁻¹ * (Real.cos (slantPhase c₁ c₂ θ s) *
          (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2))))) s :=
    ((hf.mul hφ.cos).sub (hφ.sin.const_mul (Real.cos θ)⁻¹)).const_mul c₁
  have hv1' := hnum1.div hrt_d hrt
  have hv2' := hnum2.div hrt_d hrt
  have hvec2 := hasDerivAt_vec3 hv1' hv2' (hasDerivAt_const s (0 : ℝ))
  have hfn_eq : (fun s : ℝ ↦ (toLp 2 ![
      ((fun t ↦ -(c₁ * ((c₁ * t + c₂) * Real.sin (slantPhase c₁ c₂ θ t) +
        (Real.cos θ)⁻¹ * Real.cos (slantPhase c₁ c₂ θ t)))) /
        fun t ↦ Real.sqrt (1 + (c₁ * t + c₂) ^ 2)) s,
      ((fun t ↦ c₁ * ((c₁ * t + c₂) * Real.cos (slantPhase c₁ c₂ θ t) -
        (Real.cos θ)⁻¹ * Real.sin (slantPhase c₁ c₂ θ t))) /
        fun t ↦ Real.sqrt (1 + (c₁ * t + c₂) ^ 2)) s,
      0] : ℝ³)) = fun t : ℝ ↦ (toLp 2 ![v1 t, v2 t, 0] : ℝ³) :=
    funext fun t ↦ by simp [v1, v2, neg_div]
  rw [hfn_eq] at hvec2
  have hev : (fun t : ℝ ↦ (toLp 2 ![v1 t, v2 t, 0] : ℝ³)) =
      deriv (explicitSlantHelixODECoeff c₁ c₂ θ) :=
    funext fun t ↦ (hv_has t).deriv.symm
  rw [← hev]
  refine hvec2.congr_deriv ?_
  ext i
  have htan : Real.tan θ = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h4 : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 4 = (1 + (c₁ * s + c₂) ^ 2) ^ 2 := by
    calc Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 4
        = (Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2) ^ 2 := by ring
      _ = (1 + (c₁ * s + c₂) ^ 2) ^ 2 := by rw [hsq]
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply,
      smul_eq_mul]
    rw [explicitSlantHelixODECoeff_apply_zero, slantPhase, htan]
    generalize (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂) = φ
    field_simp [hpos.ne', hcos]
    rw [h4, hsq]
    linear_combination -(c₁ ^ 2 * Real.sin φ * (1 + (c₁ * s + c₂) ^ 2) ^ 2) * hsc
  · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.smul_apply, smul_eq_mul]
    rw [explicitSlantHelixODECoeff_apply_one, slantPhase, htan]
    generalize (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂) = φ
    field_simp [hpos.ne', hcos]
    rw [h4, hsq]
    linear_combination c₁ ^ 2 * Real.cos φ * (1 + (c₁ * s + c₂) ^ 2) ^ 2 * hsc
  · simp

/-! ### Principal Normal Template and Explicit Position Vector -/

/-- The unit vector field
$$n(s) = \Bigl(\sin\theta \cos\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\
  \sin\theta \sin\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\ \cos\theta\Bigr)$$
obtained by integrating $\kappa(s) v(s)$ with $A_1 = A_2 = 1 / |c_1|$. -/
noncomputable def explicitSlantHelixNormal (c₁ c₂ θ s : ℝ) : ℝ³ :=
  toLp 2 ![
    Real.sin θ * Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
    Real.sin θ * Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
    Real.cos θ]

/-- Definitional unfolding of `explicitSlantHelixNormal`. -/
lemma explicitSlantHelixNormal_def (c₁ c₂ θ s : ℝ) :
    explicitSlantHelixNormal c₁ c₂ θ s =
      toLp 2 ![
        Real.sin θ * Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
        Real.sin θ * Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)),
        Real.cos θ] := by
  rfl

/-- First coordinate of `explicitSlantHelixNormal`. -/
@[simp, grind =]
lemma explicitSlantHelixNormal_apply_zero (c₁ c₂ θ s : ℝ) :
    (explicitSlantHelixNormal c₁ c₂ θ s).ofLp 0 =
      Real.sin θ * Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)) := by
  rfl

/-- Second coordinate of `explicitSlantHelixNormal`. -/
@[simp, grind =]
lemma explicitSlantHelixNormal_apply_one (c₁ c₂ θ s : ℝ) :
    (explicitSlantHelixNormal c₁ c₂ θ s).ofLp 1 =
      Real.sin θ * Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)) := by
  rfl

/-- Third coordinate of `explicitSlantHelixNormal`. -/
@[simp, grind =]
lemma explicitSlantHelixNormal_apply_two (c₁ c₂ θ s : ℝ) :
    (explicitSlantHelixNormal c₁ c₂ θ s).ofLp 2 = Real.cos θ := by
  rfl

/-- The vector field `explicitSlantHelixNormal` has Euclidean norm $1$ everywhere. -/
theorem norm_explicitSlantHelixNormal (c₁ c₂ θ s : ℝ) :
    ‖explicitSlantHelixNormal c₁ c₂ θ s‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, explicitSlantHelixNormal_apply_zero,
    explicitSlantHelixNormal_apply_one, explicitSlantHelixNormal_apply_two]
  set φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
  calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
      = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by linarith [Real.sin_sq_add_cos_sq θ]

/-- The inner product of `explicitSlantHelixNormal` with the third basis vector $e_3$ is
$\cos \theta$. -/
theorem inner_explicitSlantHelixNormal_e3 (c₁ c₂ θ s : ℝ) :
    ⟪explicitSlantHelixNormal c₁ c₂ θ s, (toLp 2 ![0, 0, 1] : ℝ³)⟫ = Real.cos θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, star_trivial]

/-- Differentiating `explicitSlantHelixNormal` recovers
$$n'(s) = \frac{c_1 \tan \theta}{(1 + (c_1 s + c_2)^2)^{3/2}} v(s).$$ -/
theorem hasDerivAt_explicitSlantHelixNormal (c₁ c₂ θ s : ℝ) :
    HasDerivAt (explicitSlantHelixNormal c₁ c₂ θ)
      ((c₁ * Real.tan θ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) •
        explicitSlantHelixODECoeff c₁ c₂ θ s) s := by
  have hφ := hasDerivAt_slantPhase c₁ c₂ θ s
  have h0 := hφ.cos.const_mul (Real.sin θ)
  have h1 := hφ.sin.const_mul (Real.sin θ)
  have h2 := hasDerivAt_const s (Real.cos θ)
  have hvec := hasDerivAt_vec3 h0 h1 h2
  have heq : (fun t : ℝ ↦ (toLp 2 ![
      Real.sin θ * Real.cos (slantPhase c₁ c₂ θ t),
      Real.sin θ * Real.sin (slantPhase c₁ c₂ θ t),
      Real.cos θ] : ℝ³)) = explicitSlantHelixNormal c₁ c₂ θ := rfl
  rw [heq] at hvec
  refine hvec.congr_deriv ?_
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply,
      smul_eq_mul]
    rw [explicitSlantHelixODECoeff_apply_zero, rpow_three_halves_eq_mul_sqrt hpos.le,
      Real.tan_eq_sin_div_cos, slantPhase]
    field_simp [hrt]
  · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.smul_apply, smul_eq_mul]
    rw [explicitSlantHelixODECoeff_apply_one, rpow_three_halves_eq_mul_sqrt hpos.le,
      Real.tan_eq_sin_div_cos, slantPhase]
    field_simp [hrt]
  · simp

/-- The explicit family of rectifying slant helices in $\mathbb{R}^3$ (Equation (11)):
$$\alpha(s) = -\frac{\sqrt{1 + (c_1 s + c_2)^2}}{c_1} \Bigl(
  \cos\theta \cos\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\
  \cos\theta \sin\bigl(\sec\theta \arctan(c_1 s + c_2)\bigr),\ -\sin\theta\Bigr).$$ -/
noncomputable def rectifyingSlantHelixCurve (c₁ c₂ θ s : ℝ) : ℝ³ :=
  let r := -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁)
  let φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
  toLp 2 ![r * (Real.cos θ * Real.cos φ), r * (Real.cos θ * Real.sin φ), r * (-Real.sin θ)]

/-- Definitional unfolding of `rectifyingSlantHelixCurve`. -/
lemma rectifyingSlantHelixCurve_def (c₁ c₂ θ s : ℝ) :
    rectifyingSlantHelixCurve c₁ c₂ θ s =
      let r := -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁)
      let φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
      toLp 2 ![r * (Real.cos θ * Real.cos φ), r * (Real.cos θ * Real.sin φ),
        r * (-Real.sin θ)] := by
  rfl

/-- First coordinate of `rectifyingSlantHelixCurve`. -/
@[simp, grind =]
lemma rectifyingSlantHelixCurve_apply_zero (c₁ c₂ θ s : ℝ) :
    (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 0 =
      -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁) *
        (Real.cos θ * Real.cos ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂))) := by
  rfl

/-- Second coordinate of `rectifyingSlantHelixCurve`. -/
@[simp, grind =]
lemma rectifyingSlantHelixCurve_apply_one (c₁ c₂ θ s : ℝ) :
    (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 1 =
      -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁) *
        (Real.cos θ * Real.sin ((Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂))) := by
  rfl

/-- Third coordinate of `rectifyingSlantHelixCurve`. -/
@[simp, grind =]
lemma rectifyingSlantHelixCurve_apply_two (c₁ c₂ θ s : ℝ) :
    (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 2 =
      -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁) * (-Real.sin θ) := by
  rfl

/-- `rectifyingSlantHelixCurve` is $C^n$ smooth on $\mathbb{R}$ for every $n$. -/
theorem contDiff_rectifyingSlantHelixCurve (c₁ c₂ θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rectifyingSlantHelixCurve c₁ c₂ θ) := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  have hr : ContDiff ℝ n (fun s : ℝ ↦ -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁)) :=
    ((contDiff_sqrt_one_add_aff_sq c₁ c₂).div_const c₁).neg
  have hφ : ContDiff ℝ n (slantPhase c₁ c₂ θ) := contDiff_slantPhase c₁ c₂ θ
  fin_cases i
  · exact hr.mul (contDiff_const.mul (Real.contDiff_cos.comp hφ))
  · exact hr.mul (contDiff_const.mul (Real.contDiff_sin.comp hφ))
  · exact hr.mul contDiff_const

/-- Explicit unit tangent velocity vector field $\alpha'(s)$ of `rectifyingSlantHelixCurve`. -/
noncomputable def rectifyingSlantHelixVelocity (c₁ c₂ θ s : ℝ) : ℝ³ :=
  let d := Real.sqrt (1 + (c₁ * s + c₂) ^ 2)
  let f := c₁ * s + c₂
  let φ := (Real.cos θ)⁻¹ * Real.arctan f
  toLp 2 ![
    (Real.sin φ - f * Real.cos θ * Real.cos φ) / d,
    -(Real.cos φ + f * Real.cos θ * Real.sin φ) / d,
    f * Real.sin θ / d]

/-- Definitional unfolding of `rectifyingSlantHelixVelocity`. -/
lemma rectifyingSlantHelixVelocity_def (c₁ c₂ θ s : ℝ) :
    rectifyingSlantHelixVelocity c₁ c₂ θ s =
      let d := Real.sqrt (1 + (c₁ * s + c₂) ^ 2)
      let f := c₁ * s + c₂
      let φ := (Real.cos θ)⁻¹ * Real.arctan f
      toLp 2 ![
        (Real.sin φ - f * Real.cos θ * Real.cos φ) / d,
        -(Real.cos φ + f * Real.cos θ * Real.sin φ) / d,
        f * Real.sin θ / d] := by
  rfl

private lemma norm_rectifyingSlantHelixVelocity (c₁ c₂ θ s : ℝ) :
    ‖rectifyingSlantHelixVelocity c₁ c₂ θ s‖ = 1 := by
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2 = 1 + (c₁ * s + c₂) ^ 2 :=
    Real.sq_sqrt hpos.le
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rectifyingSlantHelixVelocity,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set f := c₁ * s + c₂
  set φ := (Real.cos θ)⁻¹ * Real.arctan f
  set d := Real.sqrt (1 + f ^ 2)
  have hd : d ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hdsq : d ^ 2 = 1 + f ^ 2 := hsq
  calc ((Real.sin φ - f * Real.cos θ * Real.cos φ) / d) ^ 2 +
        (-(Real.cos φ + f * Real.cos θ * Real.sin φ) / d) ^ 2 +
        (f * Real.sin θ / d) ^ 2
      = ((Real.sin φ ^ 2 + Real.cos φ ^ 2) +
          f ^ 2 * (Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.sin θ ^ 2)) /
          d ^ 2 := by ring
    _ = (1 + f ^ 2 * (Real.cos θ ^ 2 * 1 + Real.sin θ ^ 2)) / d ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]
    _ = (1 + f ^ 2) / d ^ 2 := by
        have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        rw [mul_one, hsc, mul_one]
    _ = 1 := by rw [hdsq, div_self hpos.ne']

/-- First derivative of `rectifyingSlantHelixCurve` for $c_1 \neq 0$ and $\cos \theta \neq 0$. -/
theorem hasDerivAt_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0) (hcos : Real.cos θ ≠ 0)
    (s : ℝ) :
    HasDerivAt (rectifyingSlantHelixCurve c₁ c₂ θ)
      (rectifyingSlantHelixVelocity c₁ c₂ θ s) s := by
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have h0 := ((hasDerivAt_sqrt_mul_cos_slantPhase c₁ c₂ θ s).const_mul
    (-(Real.cos θ / c₁)))
  have h1 := ((hasDerivAt_sqrt_mul_sin_slantPhase c₁ c₂ θ s).const_mul
    (-(Real.cos θ / c₁)))
  have h2 := (hasDerivAt_sqrt_one_add_aff_sq c₁ c₂ s).const_mul (Real.sin θ / c₁)
  have hvec := hasDerivAt_vec3 h0 h1 h2
  have heq : (fun t : ℝ ↦ (toLp 2 ![
      -(Real.cos θ / c₁) * (Real.sqrt (1 + (c₁ * t + c₂) ^ 2) * Real.cos (slantPhase c₁ c₂ θ t)),
      -(Real.cos θ / c₁) * (Real.sqrt (1 + (c₁ * t + c₂) ^ 2) * Real.sin (slantPhase c₁ c₂ θ t)),
      Real.sin θ / c₁ * Real.sqrt (1 + (c₁ * t + c₂) ^ 2)] : ℝ³)) =
      rectifyingSlantHelixCurve c₁ c₂ θ := by
    ext t i
    fin_cases i <;> simp [rectifyingSlantHelixCurve_def, slantPhase, mul_comm] <;> ring
  rw [heq] at hvec
  refine hvec.congr_deriv ?_
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, rectifyingSlantHelixVelocity,
      slantPhase]
    change -(Real.cos θ / c₁) * _ = _
    field_simp [hc₁, hcos, hrt]
    ring
  · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      rectifyingSlantHelixVelocity, slantPhase]
    change -(Real.cos θ / c₁) * _ = _
    field_simp [hc₁, hcos, hrt]
    ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, rectifyingSlantHelixVelocity]
    field_simp [hc₁, hrt]

/-- For $c_1 \neq 0$ and $\cos \theta \neq 0$, `rectifyingSlantHelixCurve` is unit speed
everywhere on $\mathbb{R}$. -/
theorem norm_deriv_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0) (hcos : Real.cos θ ≠ 0)
    (s : ℝ) :
    ‖deriv (rectifyingSlantHelixCurve c₁ c₂ θ) s‖ = 1 := by
  rw [(hasDerivAt_rectifyingSlantHelixCurve hc₁ hcos s).deriv]
  exact norm_rectifyingSlantHelixVelocity c₁ c₂ θ s

/-- Second derivative of `rectifyingSlantHelixCurve` (verifying the double integral in Section 3):
$$\alpha''(s) = \frac{c_1 \tan \theta}{(1 + (c_1 s + c_2)^2)^{3/2}} n(s).$$ -/
theorem hasDerivAt_second_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (s : ℝ) :
    HasDerivAt (deriv (rectifyingSlantHelixCurve c₁ c₂ θ))
      ((c₁ * Real.tan θ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) •
        explicitSlantHelixNormal c₁ c₂ θ s) s := by
  have hev : deriv (rectifyingSlantHelixCurve c₁ c₂ θ) =
      rectifyingSlantHelixVelocity c₁ c₂ θ :=
    funext fun t ↦ (hasDerivAt_rectifyingSlantHelixCurve hc₁ hcos t).deriv
  rw [hev]
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2 = 1 + (c₁ * s + c₂) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hf : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) c₁ s := by
    simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
  have hφ := hasDerivAt_slantPhase c₁ c₂ θ s
  have hrt_d := hasDerivAt_sqrt_one_add_aff_sq c₁ c₂ s
  have hnum0 : HasDerivAt
      (fun t : ℝ ↦ Real.sin (slantPhase c₁ c₂ θ t) -
        (c₁ * t + c₂) * Real.cos θ * Real.cos (slantPhase c₁ c₂ θ t))
      (Real.cos (slantPhase c₁ c₂ θ s) * (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2)) -
        ((c₁ * Real.cos θ) * Real.cos (slantPhase c₁ c₂ θ s) +
          ((c₁ * s + c₂) * Real.cos θ) * (-Real.sin (slantPhase c₁ c₂ θ s) *
            (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2))))) s :=
    hφ.sin.sub ((hf.mul_const (Real.cos θ)).mul hφ.cos)
  have hnum1 : HasDerivAt
      (fun t : ℝ ↦ -(Real.cos (slantPhase c₁ c₂ θ t) +
        (c₁ * t + c₂) * Real.cos θ * Real.sin (slantPhase c₁ c₂ θ t)))
      (-(-Real.sin (slantPhase c₁ c₂ θ s) * (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2)) +
        ((c₁ * Real.cos θ) * Real.sin (slantPhase c₁ c₂ θ s) +
          ((c₁ * s + c₂) * Real.cos θ) * (Real.cos (slantPhase c₁ c₂ θ s) *
            (c₁ * (Real.cos θ)⁻¹ / (1 + (c₁ * s + c₂) ^ 2)))))) s :=
    (hφ.cos.add ((hf.mul_const (Real.cos θ)).mul hφ.sin)).neg
  have hnum2 : HasDerivAt (fun t : ℝ ↦ (c₁ * t + c₂) * Real.sin θ) (c₁ * Real.sin θ) s :=
    hf.mul_const (Real.sin θ)
  have hv0 := hnum0.div hrt_d hrt
  have hv1 := hnum1.div hrt_d hrt
  have hv2 := hnum2.div hrt_d hrt
  have hvec := hasDerivAt_vec3 hv0 hv1 hv2
  refine hvec.congr_deriv ?_
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.smul_apply,
      slantPhase, smul_eq_mul]
    rw [explicitSlantHelixNormal_apply_zero, rpow_three_halves_eq_mul_sqrt hpos.le,
      Real.tan_eq_sin_div_cos]
    generalize (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂) = φ
    field_simp [hpos.ne', hcos, hrt]
    rw [hsq]
    linear_combination -(Real.cos φ * (1 + (c₁ * s + c₂) ^ 2)) * hsc
  · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.smul_apply, slantPhase, smul_eq_mul]
    rw [explicitSlantHelixNormal_apply_one, rpow_three_halves_eq_mul_sqrt hpos.le,
      Real.tan_eq_sin_div_cos]
    generalize (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂) = ψ
    field_simp [hpos.ne', hcos, hrt]
    rw [hsq]
    linear_combination -(Real.sin ψ * (1 + (c₁ * s + c₂) ^ 2)) * hsc
  · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
    rw [explicitSlantHelixNormal_apply_two, rpow_three_halves_eq_mul_sqrt hpos.le,
      Real.tan_eq_sin_div_cos]
    field_simp [hpos.ne', hcos, hrt]
    rw [hsq]
    ring

/-! ### Lemma 1: Conical Rectifying Slant Helix Family -/

/-- **Lemma 1 (cone incidence)**: for $c_1 \neq 0$ and $\cos \theta \neq 0$, every point
$(x, y, z) = \alpha(s)$ on `rectifyingSlantHelixCurve c₁ c₂ θ` lies on the cone
$$\tan^2(\theta)(x^2 + y^2) = z^2.$$ -/
theorem rectifyingSlantHelixCurve_lies_on_cone {c₁ c₂ θ : ℝ} (_hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (s : ℝ) :
    Real.tan θ ^ 2 *
      ((rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 0 ^ 2 +
        (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 1 ^ 2) =
      (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 2 ^ 2 := by
  simp only [rectifyingSlantHelixCurve_apply_zero, rectifyingSlantHelixCurve_apply_one,
    rectifyingSlantHelixCurve_apply_two, Real.tan_eq_sin_div_cos]
  set r := -(Real.sqrt (1 + (c₁ * s + c₂) ^ 2) / c₁)
  set φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
  have hxy : (r * (Real.cos θ * Real.cos φ)) ^ 2 + (r * (Real.cos θ * Real.sin φ)) ^ 2 =
      r ^ 2 * Real.cos θ ^ 2 := by
    calc (r * (Real.cos θ * Real.cos φ)) ^ 2 + (r * (Real.cos θ * Real.sin φ)) ^ 2
        = r ^ 2 * Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = r ^ 2 * Real.cos θ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 * Real.cos θ ^ 2 := mul_one _
  rw [hxy]
  field_simp [hcos, _hc₁]

/-- **Lemma 1 (curvature)**: for $c_1 \neq 0$ and $\cos \theta \neq 0$, the Frenet curvature of
`rectifyingSlantHelixCurve c₁ c₂ θ` at every $s \in \mathbb{R}$ is
$$\kappa_\alpha(s) = \frac{|c_1 \tan \theta|}{((c_1 s + c_2)^2 + 1)^{3/2}}.$$ -/
theorem frenetCurvature_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (s : ℝ) :
    frenetCurvature (rectifyingSlantHelixCurve c₁ c₂ θ) s =
      |c₁ * Real.tan θ| / ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
  have hγ : ContDiffAt ℝ 2 (rectifyingSlantHelixCurve c₁ c₂ θ) s :=
    (contDiff_rectifyingSlantHelixCurve c₁ c₂ θ).contDiffAt
  have hunit : ∀ᶠ t in nhds s, ‖deriv (rectifyingSlantHelixCurve c₁ c₂ θ) t‖ = 1 :=
    Filter.Eventually.of_forall fun t ↦ norm_deriv_rectifyingSlantHelixCurve hc₁ hcos t
  rw [frenetCurvature_of_unitSpeed hγ hunit,
    (hasDerivAt_second_rectifyingSlantHelixCurve hc₁ hcos s).deriv,
    norm_smul, norm_explicitSlantHelixNormal, mul_one, Real.norm_eq_abs, abs_div]
  have hpos : 0 < (c₁ * s + c₂) ^ 2 + 1 := by positivity
  have hrpow : 0 < ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hpos _
  have hcomm : 1 + (c₁ * s + c₂) ^ 2 = (c₁ * s + c₂) ^ 2 + 1 := add_comm _ _
  rw [hcomm, abs_of_pos hrpow]

private lemma principalNormal_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (s : ℝ) :
    principalNormal (rectifyingSlantHelixCurve c₁ c₂ θ) s =
      (if 0 < c₁ * Real.tan θ then (1 : ℝ) else -1) • explicitSlantHelixNormal c₁ c₂ θ s := by
  have hγ : ContDiffAt ℝ 2 (rectifyingSlantHelixCurve c₁ c₂ θ) s :=
    (contDiff_rectifyingSlantHelixCurve c₁ c₂ θ).contDiffAt
  have hunit : ∀ᶠ t in nhds s, ‖deriv (rectifyingSlantHelixCurve c₁ c₂ θ) t‖ = 1 :=
    Filter.Eventually.of_forall fun t ↦ norm_deriv_rectifyingSlantHelixCurve hc₁ hcos t
  have hacc : curveNormalAccel (rectifyingSlantHelixCurve c₁ c₂ θ) s =
      (c₁ * Real.tan θ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) •
        explicitSlantHelixNormal c₁ c₂ θ s := by
    rw [curveNormalAccel_of_unitSpeed hγ hunit,
      (hasDerivAt_second_rectifyingSlantHelixCurve hc₁ hcos s).deriv]
  have htan : Real.tan θ ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsin hcos
  have hct : c₁ * Real.tan θ ≠ 0 := mul_ne_zero hc₁ htan
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hrpow : 0 < (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hpos _
  rw [principalNormal_def, hacc, norm_smul, norm_explicitSlantHelixNormal, mul_one,
    Real.norm_eq_abs, abs_div, abs_of_pos hrpow, smul_smul]
  congr 1
  rcases lt_trichotomy (c₁ * Real.tan θ) 0 with hneg | h0 | hpos_ct
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, abs_of_neg hneg]
    field_simp [hct, hrpow.ne']
  · exact absurd h0 hct
  · simp only [hpos_ct, ↓reduceIte, abs_of_pos hpos_ct]
    field_simp [hct, hrpow.ne']

/-- **Lemma 1 (torsion)**: for $c_1 \neq 0$, $\cos \theta \neq 0$, and $\sin \theta \neq 0$, the
Frenet torsion of `rectifyingSlantHelixCurve c₁ c₂ θ` at every $s \in \mathbb{R}$ is
$$\tau_\alpha(s) = \frac{(c_1 \tan \theta) (c_1 s + c_2)}{((c_1 s + c_2)^2 + 1)^{3/2}}.$$ -/
theorem frenetTorsion_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (s : ℝ) :
    frenetTorsion (rectifyingSlantHelixCurve c₁ c₂ θ) s =
      (c₁ * Real.tan θ) * (c₁ * s + c₂) / ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) := by
  let α := rectifyingSlantHelixCurve c₁ c₂ θ
  let f : ℝ → ℝ := fun t ↦ c₁ * t + c₂
  let q : ℝ → ℝ := fun t ↦ c₁ * Real.tan θ / (1 + f t ^ 2) ^ ((3 : ℝ) / 2)
  have htan : Real.tan θ ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsin hcos
  have hct : c₁ * Real.tan θ ≠ 0 := mul_ne_zero hc₁ htan
  have hγ3 : ContDiffAt ℝ 3 α s := (contDiff_rectifyingSlantHelixCurve c₁ c₂ θ).contDiffAt
  have hunit : ∀ t : ℝ, ‖deriv α t‖ = 1 := norm_deriv_rectifyingSlantHelixCurve hc₁ hcos
  have hreg : deriv α s ≠ 0 := by
    rw [← norm_ne_zero_iff, hunit s]
    exact one_ne_zero
  have hκ_val : frenetCurvature α s =
      |c₁ * Real.tan θ| / ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) :=
    frenetCurvature_rectifyingSlantHelixCurve hc₁ hcos s
  have hκ_pos : 0 < frenetCurvature α s := by
    rw [hκ_val]
    exact div_pos (abs_pos.mpr hct) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨_, hacc⟩ := frenetCurvature_pos_iff.mp hκ_pos
  have hT_eq : curveTangent α s = deriv α s := by
    rw [curveTangent_def, hunit s, inv_one, one_smul]
  have hdd_eq : deriv (deriv α) s =
      (frenetCurvature α s) • principalNormal α s := by
    have h1 := curveNormalAccel_of_unitSpeed (hγ3.of_le (by norm_num))
      (Filter.Eventually.of_forall hunit)
    rw [← h1, principalNormal_def, frenetCurvature_def, hunit s, one_pow, inv_one, one_mul,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hacc), one_smul]
  have hW_eq : toLp 2 (ofLp (deriv α s) ⨯₃ ofLp (deriv (deriv α) s)) =
      (frenetCurvature α s) • curveBinormal α s := by
    rw [← hT_eq, hdd_eq, curveBinormal_def]
    ext i
    simp
  have hW_norm : ‖toLp 2 (ofLp (deriv α s) ⨯₃ ofLp (deriv (deriv α) s))‖ =
      frenetCurvature α s := by
    rw [hW_eq, norm_smul, norm_curveBinormal hreg hacc, Real.norm_eq_abs, abs_of_pos hκ_pos,
      mul_one]
  have hq_has : HasDerivAt q
      (-3 * c₁ * f s * (c₁ * Real.tan θ) / (1 + f s ^ 2) ^ ((5 : ℝ) / 2)) s := by
    have hpos : 0 < 1 + f s ^ 2 := by positivity
    have hf : HasDerivAt f c₁ s := by
      simpa [f] using ((hasDerivAt_id s).const_mul c₁).add_const c₂
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + f t ^ 2) (2 * f s * c₁) s := by
      simpa [mul_assoc] using (hf.pow 2).const_add (1 : ℝ)
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + f t ^ 2) ^ ((3 : ℝ) / 2))
        (3 * c₁ * f s * Real.sqrt (1 + f s ^ 2)) s := by
      have hprod := hbase.mul (hbase.sqrt hpos.ne')
      change HasDerivAt (fun t : ℝ ↦ (1 + f t ^ 2) * Real.sqrt (1 + f t ^ 2)) _ s at hprod
      have hev : (fun t : ℝ ↦ (1 + f t ^ 2) * Real.sqrt (1 + f t ^ 2)) =
          fun t : ℝ ↦ (1 + f t ^ 2) ^ ((3 : ℝ) / 2) :=
        funext fun t ↦ (rpow_three_halves_eq_mul_sqrt (by positivity)).symm
      rw [hev] at hprod
      refine hprod.congr_deriv ?_
      have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      have hsq : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hrt]
      rw [hsq]
      ring
    have hinv := hrpow.inv (Real.rpow_pos_of_pos hpos _).ne'
    have hmul := hinv.const_mul (c₁ * Real.tan θ)
    refine (hmul.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    have h5 : (1 + f s ^ 2) ^ ((5 : ℝ) / 2) =
        (1 + f s ^ 2) ^ ((3 : ℝ) / 2) * (1 + f s ^ 2) := by
      have hsplit : ((5 : ℝ) / 2) = ((3 : ℝ) / 2) + 1 := by norm_num
      rw [hsplit, Real.rpow_add hpos, Real.rpow_one]
    have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hsq : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt hpos.le
    dsimp only [f] at hsq
    rw [h5, rpow_three_halves_eq_mul_sqrt hpos.le]
    field_simp [hrt]
  have hdd_fun : deriv (deriv α) = fun t ↦ q t • explicitSlantHelixNormal c₁ c₂ θ t :=
    funext fun t ↦ (hasDerivAt_second_rectifyingSlantHelixCurve hc₁ hcos t).deriv
  have hddd : deriv (deriv (deriv α)) s =
      (-3 * c₁ * f s * (c₁ * Real.tan θ) / (1 + f s ^ 2) ^ ((5 : ℝ) / 2)) •
        explicitSlantHelixNormal c₁ c₂ θ s +
      (q s * (c₁ * Real.tan θ / (1 + f s ^ 2) ^ ((3 : ℝ) / 2))) •
        explicitSlantHelixODECoeff c₁ c₂ θ s := by
    rw [hdd_fun]
    have hsmul : HasDerivAt (fun t ↦ q t • explicitSlantHelixNormal c₁ c₂ θ t)
        ((-3 * c₁ * f s * (c₁ * Real.tan θ) / (1 + f s ^ 2) ^ ((5 : ℝ) / 2)) •
          explicitSlantHelixNormal c₁ c₂ θ s +
        (q s * (c₁ * Real.tan θ / (1 + f s ^ 2) ^ ((3 : ℝ) / 2))) •
          explicitSlantHelixODECoeff c₁ c₂ θ s) s := by
      refine (hq_has.smul (hasDerivAt_explicitSlantHelixNormal c₁ c₂ θ s)).congr_deriv ?_
      rw [smul_smul, add_comm]
    exact hsmul.deriv
  have hN_eq := principalNormal_rectifyingSlantHelixCurve (c₂ := c₂) hc₁ hcos hsin s
  set ε : ℝ := if 0 < c₁ * Real.tan θ then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by
    dsimp [ε]; split_ifs <;> norm_num
  have hBN : ⟪curveBinormal α s, explicitSlantHelixNormal c₁ c₂ θ s⟫ = 0 := by
    have h1 := inner_curveBinormal_principalNormal α s
    rw [hN_eq, real_inner_smul_right] at h1
    have hε0 : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
    exact (mul_eq_zero.mp h1).resolve_left hε0
  have hv_decomp : explicitSlantHelixODECoeff c₁ c₂ θ s =
      (ε * f s) • curveBinormal α s - curveTangent α s := by
    have hT_coord : curveTangent α s = rectifyingSlantHelixVelocity c₁ c₂ θ s := by
      rw [hT_eq, (hasDerivAt_rectifyingSlantHelixCurve hc₁ hcos s).deriv]
    have hB_coord : curveBinormal α s =
        ε • toLp 2 (ofLp (rectifyingSlantHelixVelocity c₁ c₂ θ s) ⨯₃
          ofLp (explicitSlantHelixNormal c₁ c₂ θ s)) := by
      rw [curveBinormal_def, hT_coord, hN_eq]
      ext i
      simp
    rw [hB_coord, hT_coord]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
    have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    have hsq : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ^ 2 = 1 + (c₁ * s + c₂) ^ 2 :=
      Real.sq_sqrt hpos.le
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have heps : ∀ x : ℝ, ε * f s * (ε * x) = f s * x := fun x ↦ by
      calc ε * f s * (ε * x) = ε ^ 2 * (f s * x) := by ring
        _ = 1 * (f s * x) := by rw [hε_sq]
        _ = f s * x := one_mul _
    rw [heps]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, explicitSlantHelixODECoeff_apply_zero,
        rectifyingSlantHelixVelocity, explicitSlantHelixNormal_apply_zero,
        explicitSlantHelixNormal_apply_one, explicitSlantHelixNormal_apply_two,
        cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
      field_simp [hrt]
      linear_combination (Real.sin φ * (c₁ * s + c₂) ^ 2) * hsc - Real.sin φ * hsq
    · simp only [Fin.mk_one, Fin.isValue, explicitSlantHelixODECoeff_apply_one,
        rectifyingSlantHelixVelocity, explicitSlantHelixNormal_apply_zero,
        explicitSlantHelixNormal_apply_one, explicitSlantHelixNormal_apply_two,
        cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
      field_simp [hrt]
      linear_combination -(Real.cos φ * (c₁ * s + c₂) ^ 2) * hsc + Real.cos φ * hsq
    · simp only [Fin.reduceFinMk, Fin.isValue, explicitSlantHelixODECoeff_apply_two,
        rectifyingSlantHelixVelocity, explicitSlantHelixNormal_apply_zero,
        explicitSlantHelixNormal_apply_one, explicitSlantHelixNormal_apply_two,
        cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
      field_simp [hrt]
      dsimp only [f]
      have hsc_φ := Real.sin_sq_add_cos_sq φ
      linear_combination -(Real.sin θ * (c₁ * s + c₂)) * hsc_φ
  have hBv : ⟪curveBinormal α s, explicitSlantHelixODECoeff c₁ c₂ θ s⟫ = ε * f s := by
    rw [hv_decomp, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_curveBinormal hreg hacc, one_pow, mul_one,
      inner_curveBinormal_curveTangent, sub_zero]
  rw [frenetTorsion_eq_inner_crossProduct_div hγ3 hreg hacc, hW_norm, hW_eq, hddd,
    real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hBN, mul_zero, zero_add, hBv, hκ_val]
  have hpos : 0 < (c₁ * s + c₂) ^ 2 + 1 := by positivity
  have hrpow : ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hpos _).ne'
  have hε_ct : ε * (c₁ * Real.tan θ) = |c₁ * Real.tan θ| := by
    dsimp [ε]
    split_ifs with hgt
    · rw [one_mul, abs_of_pos hgt]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp hgt)]
  have hcomm : 1 + f s ^ 2 = (c₁ * s + c₂) ^ 2 + 1 := by dsimp [f]; ring
  dsimp [q]
  rw [hcomm]
  field_simp [abs_ne_zero.mpr hct, hrpow]
  calc c₁ * Real.tan θ * ε * f s
      = (ε * (c₁ * Real.tan θ)) * f s := by ring
    _ = |c₁ * Real.tan θ| * (c₁ * s + c₂) := by rw [hε_ct]

/-- **Lemma 1 (geodesic curvature of the normal indicatrix)**: for $c_1 \neq 0$,
$\cos \theta \neq 0$, and $\sin \theta \neq 0$, the geodesic curvature $\sigma_\alpha(s)$ of the
spherical image of the principal normal indicatrix of `rectifyingSlantHelixCurve c₁ c₂ θ` is the
constant $\cot \theta$. -/
theorem normalIndicatrixGeodesicCurvature_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (s : ℝ) :
    normalIndicatrixGeodesicCurvature (rectifyingSlantHelixCurve c₁ c₂ θ) s =
      (Real.tan θ)⁻¹ := by
  let α := rectifyingSlantHelixCurve c₁ c₂ θ
  let ε : ℝ := if 0 < c₁ * Real.tan θ then 1 else -1
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have htan : Real.tan θ ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsin hcos
  have hct : c₁ * Real.tan θ ≠ 0 := mul_ne_zero hc₁ htan
  have hκ_eq := frenetCurvature_rectifyingSlantHelixCurve (c₂ := c₂) hc₁ hcos
  have hτ_eq := frenetTorsion_rectifyingSlantHelixCurve (c₂ := c₂) hc₁ hcos hsin
  have hpos : 0 < (c₁ * s + c₂) ^ 2 + 1 := by positivity
  have hκ_pos : 0 < frenetCurvature α s := by
    rw [hκ_eq s]
    exact div_pos (abs_pos.mpr hct) (Real.rpow_pos_of_pos hpos _)
  have hratio : ∀ t : ℝ, frenetTorsion α t / frenetCurvature α t = ε * (c₁ * t + c₂) := fun t ↦ by
    have ht_pos : 0 < (c₁ * t + c₂) ^ 2 + 1 := by positivity
    have ht_rpow : ((c₁ * t + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos ht_pos _).ne'
    rw [hτ_eq t, hκ_eq t]
    field_simp [abs_ne_zero.mpr hct, ht_rpow]
    dsimp [ε]
    split_ifs with hgt
    · rw [abs_of_pos hgt]; ring
    · rw [abs_of_nonpos (not_lt.mp hgt)]; ring
  have hderiv : deriv (fun t ↦ frenetTorsion α t / frenetCurvature α t) s = ε * c₁ := by
    have heq : (fun t ↦ frenetTorsion α t / frenetCurvature α t) = fun t ↦ ε * (c₁ * t + c₂) :=
      funext hratio
    rw [heq]
    have hd : HasDerivAt (fun t : ℝ ↦ ε * (c₁ * t + c₂)) (ε * c₁) s := by
      simpa using (((hasDerivAt_id s).const_mul c₁).add_const c₂).const_mul ε
    exact hd.deriv
  rw [normalIndicatrixGeodesicCurvature_eq_deriv_div hκ_pos, hderiv, hratio s, hκ_eq s,
    rpow_three_halves_eq_mul_sqrt hpos.le]
  have hrt : Real.sqrt ((c₁ * s + c₂) ^ 2 + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq_eq : 1 + (ε * (c₁ * s + c₂)) ^ 2 = (c₁ * s + c₂) ^ 2 + 1 := by
    calc 1 + (ε * (c₁ * s + c₂)) ^ 2 = 1 + ε ^ 2 * (c₁ * s + c₂) ^ 2 := by ring
      _ = 1 + 1 * (c₁ * s + c₂) ^ 2 := by rw [hε_sq]
      _ = (c₁ * s + c₂) ^ 2 + 1 := by ring
  rw [hsq_eq]
  field_simp [abs_ne_zero.mpr hct, hpos.ne', hrt, htan]
  dsimp [ε]
  split_ifs with hgt
  · rw [abs_of_pos hgt]
    ring
  · rw [abs_of_nonpos (not_lt.mp hgt)]
    ring

/-- **Lemma 1 (main conclusion)**: for $c_1 \neq 0$, $c_2 \in \mathbb{R}$, $\cos \theta \neq 0$,
and $\sin \theta \neq 0$, `rectifyingSlantHelixCurve c₁ c₂ θ` is a unit-speed rectifying slant
helix on every parameter set $I \subseteq \mathbb{R}$ and lies on the cone
$\tan^2(\theta)(x^2 + y^2) = z^2$. -/
theorem isRectifyingSlantHelixOn_rectifyingSlantHelixCurve {c₁ c₂ θ : ℝ} (hc₁ : c₁ ≠ 0)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) (I : Set ℝ) :
    (∀ s ∈ I, ‖deriv (rectifyingSlantHelixCurve c₁ c₂ θ) s‖ = 1) ∧
    IsRectifyingSlantHelixOn (rectifyingSlantHelixCurve c₁ c₂ θ) I ∧
    (∀ s ∈ I, Real.tan θ ^ 2 *
      ((rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 0 ^ 2 +
        (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 1 ^ 2) =
      (rectifyingSlantHelixCurve c₁ c₂ θ s).ofLp 2 ^ 2) := by
  refine ⟨fun s _ ↦ norm_deriv_rectifyingSlantHelixCurve hc₁ hcos s,
    isRectifyingSlantHelixOn_iff.mpr
      ⟨isSlantHelixOn_iff.mpr ?_, isRectifyingPlaneCurveOn_iff.mpr ?_⟩,
    fun s _ ↦ rectifyingSlantHelixCurve_lies_on_cone hc₁ hcos s⟩
  · let ε : ℝ := if 0 < c₁ * Real.tan θ then 1 else -1
    refine ⟨toLp 2 ![0, 0, 1], ?_, ε * Real.cos θ, fun s _ ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    · rw [principalNormal_rectifyingSlantHelixCurve hc₁ hcos hsin s, real_inner_smul_left,
        inner_explicitSlantHelixNormal_e3]
  · intro s _
    rw [principalNormal_rectifyingSlantHelixCurve hc₁ hcos hsin s, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_trivial,
      rectifyingSlantHelixCurve_apply_zero, rectifyingSlantHelixCurve_apply_one,
      rectifyingSlantHelixCurve_apply_two, explicitSlantHelixNormal_apply_zero,
      explicitSlantHelixNormal_apply_one, explicitSlantHelixNormal_apply_two]
    set φ := (Real.cos θ)⁻¹ * Real.arctan (c₁ * s + c₂)
    set ε : ℝ := if 0 < c₁ * Real.tan θ then 1 else -1
    have hsc := Real.sin_sq_add_cos_sq φ
    linear_combination -(ε * Real.sin θ * Real.cos θ *
      Real.sqrt (1 + (c₁ * s + c₂) ^ 2) * c₁⁻¹) * hsc

end Papers.arxiv_1602_03413
