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

public import Papers.arxiv_1602_03413.Preliminaries

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curvature, Torsion, and Linear Differential Equation of Rectifying Slant Helices

This module formalizes Section 3 (`Rectifying Slant Helices in E^3`, Theorems 3–5) of Altunkaya,
Aksoyak, Kula, and Aytekin, *On rectifying slant helices in Euclidean 3-space*
(`arXiv:1602.03413v2`), on the canonical Frenet–Serret apparatus of `EuclideanSpace ℝ (Fin 3)`:

1. **Rectifying slant helices** (`IsRectifyingSlantHelixOn`,
   `IsCongruentToRectifyingSlantHelixOn`): unit-speed slant helices whose position vector lies
   in their rectifying plane (or does so up to a Euclidean rigid motion).
2. **Curvature and torsion characterization** (`isCongruentToRectifyingSlantHelixOn_Ioo_iff`,
   `IsRectifyingSlantHelixOn.curvature_torsion_eq_Ioo`, Theorem 3): a $C^4$ unit-speed space
   curve $\alpha$ on $(a, b)$ with $\kappa_\alpha > 0$ is congruent to a rectifying slant helix
   (equivalently, some translate $\alpha + p_0$ is a rectifying slant helix) if and only if
   $$\kappa_\alpha(s) = \frac{c_3}{(1 + (c_1 s + c_2)^2)^{3/2}}, \qquad
     \tau_\alpha(s) = \frac{c_3 (c_1 s + c_2)}{(1 + (c_1 s + c_2)^2)^{3/2}}$$
   for constants $c_1 \neq 0$, $c_2 \in \mathbb{R}$, and $c_3 > 0$.
3. **Determination of $c_3$ via the slant angle $\theta$**
   (`curvature_torsion_eq_tan_of_rectifying_slantHelixWithAngle_Ioo`, Theorem 4): if $\alpha$ is
   congruent to a rectifying curve with $\tau_\alpha / \kappa_\alpha = c_1 s + c_2$ ($c_1 \neq 0$)
   and its principal normal makes a constant angle $\theta$ with a unit vector $u$, then
   $c_3 = |c_1 \tan \theta|$.
4. **Second-order linear vector ODE for $v = N_\alpha' / \kappa_\alpha$**
   (`principalNormalDivCurvature`,
   `hasDerivAt_second_principalNormalDivCurvature_of_rectifyingSlantHelix`, Theorem 5):
   $$v''(s) + \frac{(c_1 \tan \theta)^2}{(1 + (c_1 s + c_2)^2)^2} v(s) = 0.$$

## Main declarations

- `Papers.arxiv_1602_03413.IsRectifyingSlantHelixOn`,
  `Papers.arxiv_1602_03413.IsCongruentToRectifyingSlantHelixOn`: rectifying slant helix
  predicates on parameter sets.
- `Papers.arxiv_1602_03413.isCongruentToRectifyingSlantHelixOn_Ioo_iff`,
  `Papers.arxiv_1602_03413.IsRectifyingSlantHelixOn.curvature_torsion_eq_Ioo`: Theorem 3
  characterizing curvature and torsion of rectifying slant helices.
- `Papers.arxiv_1602_03413.curvature_torsion_eq_tan_of_rectifying_slantHelixWithAngle_Ioo`:
  Theorem 4 determining $c_3 = |c_1 \tan \theta|$.
- `Papers.arxiv_1602_03413.principalNormalDivCurvature`,
  `Papers.arxiv_1602_03413.hasDerivAt_second_principalNormalDivCurvature_of_rectifyingSlantHelix`:
  Theorem 5 deriving the second-order linear vector ODE for $v = N_\alpha' / \kappa_\alpha$.

## Source correspondence

- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:113`:
  `IsRectifyingSlantHelixOn`, `IsCongruentToRectifyingSlantHelixOn`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:115-143` (Theorem 3):
  `isCongruentToRectifyingSlantHelixOn_Ioo_iff`,
  `IsRectifyingSlantHelixOn.curvature_torsion_eq_Ioo`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:146-199` (Theorem 4):
  `curvature_torsion_eq_tan_of_rectifying_slantHelixWithAngle_Ioo`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:201-240` (Theorem 5):
  `principalNormalDivCurvature`,
  `hasDerivAt_second_principalNormalDivCurvature_of_rectifyingSlantHelix`.

## Formalization notes

- Theorem 3 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:115-121`):
  1. Invokes Chen's characterization (Theorem 2), which characterizes curves *congruent* to a
     rectifying curve; translating a rectifying slant helix by a nonzero constant vector preserves
     $\kappa$, $\tau$, and the slant-helix property while shifting $\alpha(s)$ out of its
     rectifying plane.
  2. Lists an unbound condition $\theta \neq 0 + k\pi/2$ in the statement of Theorem 3; the
     hypotheses $c_1 \neq 0$, $c_2 \in \mathbb{R}$, and $c_3 > 0$ already suffice.
- Proof of Theorem 4 (`On_rectifying_slant_helices_in_Euclidean_3-space.tex:178, 182`):
  Uses the letter $v$ instead of $u$ for the axis expansion and prints $\mp$ in $\lambda_1$
  alongside $\pm$ in $\lambda_3$, whereas $\lambda_1 = (c_1 s + c_2)\lambda_3$ carries the same
  sign factor as $\lambda_3$; the final formulas for $\kappa$ and $\tau$ are unaffected.
-/

public section

open Set InnerProductGeometry
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_1602_03413

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Elementary Fractional-Power and Derivative Helpers -/

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_three_halves_pos {x : ℝ} (hx : 0 < x) : 0 < x ^ ((3 : ℝ) / 2) :=
  Real.rpow_pos_of_pos hx _

private lemma hasDerivAt_inv_sqrt_one_add_sq {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ (Real.sqrt (1 + f t ^ 2))⁻¹)
      (-(f s * f') / ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) s := by
  have hpos : 0 < 1 + f s ^ 2 := by positivity
  have h1 : HasDerivAt (fun t ↦ 1 + f t ^ 2) (2 * f s * f') s := by
    simpa [mul_assoc] using (hf.pow 2).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t ↦ Real.sqrt (1 + f t ^ 2))
      ((2 * f s * f') / (2 * Real.sqrt (1 + f s ^ 2))) s := h1.sqrt hpos.ne'
  have h3 := h2.inv (Real.sqrt_ne_zero'.mpr hpos)
  refine h3.congr_deriv ?_
  have hsq : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt hpos.le
  have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp [hrt]
  rw [hsq]

private lemma hasDerivAt_div_sqrt_one_add_sq {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ f t / Real.sqrt (1 + f t ^ 2))
      (f' / ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) s := by
  have hpos : 0 < 1 + f s ^ 2 := by positivity
  have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hprod := hf.mul (hasDerivAt_inv_sqrt_one_add_sq hf)
  refine (hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (div_eq_mul_inv (f t) _).symm)).congr_deriv ?_
  field_simp [hrt]
  ring

/-! ### Rectifying Slant Helices and Translation Invariance -/

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a *rectifying slant helix* on
$I \subseteq \mathbb{R}$ if it is a slant helix on $I$ whose position vector $\gamma(s)$ always
lies in its rectifying plane ($\langle \gamma(s), N_\gamma(s) \rangle = 0$ for all $s \in I$). -/
def IsRectifyingSlantHelixOn (γ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  IsSlantHelixOn γ I ∧ IsRectifyingPlaneCurveOn γ I

/-- Definitional unfolding of `IsRectifyingSlantHelixOn`. -/
lemma isRectifyingSlantHelixOn_def (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsRectifyingSlantHelixOn γ I = (IsSlantHelixOn γ I ∧ IsRectifyingPlaneCurveOn γ I) := by
  rfl

/-- Logical characterization of `IsRectifyingSlantHelixOn`. -/
@[simp, grind =]
lemma isRectifyingSlantHelixOn_iff {γ : ℝ → ℝ³} {I : Set ℝ} :
    IsRectifyingSlantHelixOn γ I ↔ IsSlantHelixOn γ I ∧ IsRectifyingPlaneCurveOn γ I := by
  rfl

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is *congruent to a rectifying slant helix*
on $I \subseteq \mathbb{R}$ if it is a slant helix on $I$ and congruent (via a proper Euclidean
rigid motion) to a rectifying plane curve on $I$. -/
def IsCongruentToRectifyingSlantHelixOn (γ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  IsSlantHelixOn γ I ∧ IsCongruentToRectifyingCurveOn γ I

/-- Definitional unfolding of `IsCongruentToRectifyingSlantHelixOn`. -/
lemma isCongruentToRectifyingSlantHelixOn_def (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsCongruentToRectifyingSlantHelixOn γ I =
      (IsSlantHelixOn γ I ∧ IsCongruentToRectifyingCurveOn γ I) := by
  rfl

/-- Logical characterization of `IsCongruentToRectifyingSlantHelixOn`. -/
@[simp, grind =]
lemma isCongruentToRectifyingSlantHelixOn_iff {γ : ℝ → ℝ³} {I : Set ℝ} :
    IsCongruentToRectifyingSlantHelixOn γ I ↔
      IsSlantHelixOn γ I ∧ IsCongruentToRectifyingCurveOn γ I := by
  rfl

/-- Every rectifying slant helix is congruent to a rectifying slant helix. -/
theorem IsRectifyingSlantHelixOn.isCongruentToRectifyingSlantHelixOn {γ : ℝ → ℝ³} {I : Set ℝ}
    (h : IsRectifyingSlantHelixOn γ I) : IsCongruentToRectifyingSlantHelixOn γ I :=
  ⟨h.1, h.2.isCongruentToRectifyingCurveOn⟩

/-- Translating a $C^2$ slant helix on an open set by a constant vector preserves the slant-helix
property. -/
theorem IsSlantHelixOn.add_const_of_isOpen {γ : ℝ → ℝ³} {I : Set ℝ} (hI : IsOpen I)
    (hγ : ContDiffOn ℝ 2 γ I) (h : IsSlantHelixOn γ I) (p₀ : ℝ³) :
    IsSlantHelixOn (fun s ↦ γ s + p₀) I := by
  rcases isSlantHelixOn_iff.mp h with ⟨u, hu, c, hc⟩
  rw [isSlantHelixOn_iff]
  refine ⟨u, hu, c, fun s hs ↦ ?_⟩
  have hN := principalNormal_rigidMotion (LinearIsometryEquiv.refl ℝ ℝ³).toLinearIsometry p₀
    (hγ.contDiffAt (hI.mem_nhds hs))
  change principalNormal (fun t ↦ γ t + p₀) s = principalNormal γ s at hN
  rw [hN, hc s hs]

/-! ### Theorem 3: Curvature and Torsion of Rectifying Slant Helices -/

private lemma geodesicCurvature_of_curvature_torsion_eq {γ : ℝ → ℝ³} {a b c₁ c₂ c₃ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₃ : 0 < c₃)
    (hκ : ∀ s ∈ Ioo a b,
      frenetCurvature γ s = c₃ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2))
    (hτ : ∀ s ∈ Ioo a b,
      frenetTorsion γ s = c₃ * (c₁ * s + c₂) / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) :
    ∀ s ∈ Ioo a b, normalIndicatrixGeodesicCurvature γ s = c₁ / c₃ := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  intro s hs
  have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
  have hκ_pos : 0 < frenetCurvature γ s := by
    rw [hκ s hs]
    exact div_pos hc₃ (rpow_three_halves_pos hpos)
  have hev : (fun t ↦ frenetTorsion γ t / frenetCurvature γ t) =ᶠ[nhds s]
      fun t ↦ c₁ * t + c₂ := by
    filter_upwards [hopen.mem_nhds hs] with t ht
    have ht_pos : 0 < 1 + (c₁ * t + c₂) ^ 2 := by positivity
    have ht_rpow : (1 + (c₁ * t + c₂) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
      (rpow_three_halves_pos ht_pos).ne'
    rw [hτ t ht, hκ t ht]
    field_simp [hc₃.ne', ht_rpow]
  have hderiv : deriv (fun t ↦ frenetTorsion γ t / frenetCurvature γ t) s = c₁ := by
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) c₁ s := by
      simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
    exact hd.deriv
  rw [normalIndicatrixGeodesicCurvature_eq_deriv_div hκ_pos, hderiv]
  have hratio : frenetTorsion γ s / frenetCurvature γ s = c₁ * s + c₂ := hev.self_of_nhds
  rw [hratio, hκ s hs, rpow_three_halves_eq_mul_sqrt hpos.le]
  have hrt : Real.sqrt (1 + (c₁ * s + c₂) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hden : ((1 + (c₁ * s + c₂) ^ 2) * Real.sqrt (1 + (c₁ * s + c₂) ^ 2)) ≠ 0 := by
    positivity
  field_simp [hc₃.ne', hden]

/-- **Theorem 3 (Altunkaya–Aksoyak–Kula–Aytekin)**: for a $C^4$ unit-speed space curve
$\alpha : \mathbb{R} \to \mathbb{R}^3$ on a nonempty open interval $(a, b)$ ($a < b$) with
$\kappa_\alpha(s) > 0$ for all $s \in (a, b)$, $\alpha$ is congruent to a rectifying slant helix on
$(a, b)$ if and only if there exist constants $c_1 \neq 0$, $c_2 \in \mathbb{R}$, and $c_3 > 0$
such that
$$\kappa_\alpha(s) = \frac{c_3}{(1 + (c_1 s + c_2)^2)^{3/2}}, \qquad
  \tau_\alpha(s) = \frac{c_3 (c_1 s + c_2)}{(1 + (c_1 s + c_2)^2)^{3/2}}$$
for all $s \in (a, b)$. -/
theorem isCongruentToRectifyingSlantHelixOn_Ioo_iff {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    IsCongruentToRectifyingSlantHelixOn α (Ioo a b) ↔
      ∃ c₁ c₂ c₃ : ℝ, c₁ ≠ 0 ∧ 0 < c₃ ∧
        (∀ s ∈ Ioo a b,
          frenetCurvature α s = c₃ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) ∧
        (∀ s ∈ Ioo a b,
          frenetTorsion α s = c₃ * (c₁ * s + c₂) / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨hslant, hrect⟩ ↦ ?_, fun ⟨c₁, c₂, c₃, hc₁, hc₃, hκ_eq, hτ_eq⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ :=
      (isSlantHelixOn_Ioo_iff_geodesicCurvature_const hab hα hunit hκ).mp hslant
    obtain ⟨c₁, c₂, hc₁, haff⟩ :=
      (isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine hab
        (hα.of_le (by norm_num)) hunit hκ).mp hrect
    have hderiv_aff : ∀ s ∈ Ioo a b,
        deriv (fun t ↦ frenetTorsion α t / frenetCurvature α t) s = c₁ := fun s hs ↦ by
      have hev : (fun t ↦ frenetTorsion α t / frenetCurvature α t) =ᶠ[nhds s]
          fun t ↦ c₁ * t + c₂ := by
        filter_upwards [hopen.mem_nhds hs] with t ht using haff t ht
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ c₁ * t + c₂) c₁ s := by
        simpa using ((hasDerivAt_id s).const_mul c₁).add_const c₂
      exact hd.deriv
    have hm_rel : ∀ s ∈ Ioo a b,
        m * (frenetCurvature α s * (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) = c₁ := fun s hs ↦ by
      have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
      have h1 := hm s hs
      rw [normalIndicatrixGeodesicCurvature_eq_deriv_div (hκ s hs), hderiv_aff s hs,
        haff s hs] at h1
      rw [rpow_three_halves_eq_mul_sqrt hpos.le]
      have hden : frenetCurvature α s *
          ((1 + (c₁ * s + c₂) ^ 2) * Real.sqrt (1 + (c₁ * s + c₂) ^ 2)) ≠ 0 := by
        have : 0 < Real.sqrt (1 + (c₁ * s + c₂) ^ 2) := Real.sqrt_pos.mpr hpos
        have := hκ s hs
        positivity
      exact ((div_eq_iff hden).mp h1).symm
    have hm_ne : m ≠ 0 := fun hm0 ↦ by
      have h0 := hm_rel t₀ ht₀
      rw [hm0, zero_mul] at h0
      exact hc₁ h0.symm
    let c₃ : ℝ := c₁ / m
    have hc₃ : 0 < c₃ := by
      have h0 := hm_rel t₀ ht₀
      have hpos : 0 < 1 + (c₁ * t₀ + c₂) ^ 2 := by positivity
      have hden : 0 < frenetCurvature α t₀ * (1 + (c₁ * t₀ + c₂) ^ 2) ^ ((3 : ℝ) / 2) :=
        mul_pos (hκ t₀ ht₀) (rpow_three_halves_pos hpos)
      have hc₃_eq : c₃ = frenetCurvature α t₀ * (1 + (c₁ * t₀ + c₂) ^ 2) ^ ((3 : ℝ) / 2) := by
        dsimp [c₃]
        rw [div_eq_iff hm_ne]
        linarith
      rw [hc₃_eq]
      exact hden
    have hκ_sol : ∀ s ∈ Ioo a b,
        frenetCurvature α s = c₃ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2) := fun s hs ↦ by
      have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
      have hrpow_ne : (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
        (rpow_three_halves_pos hpos).ne'
      have hs_rel := hm_rel s hs
      dsimp [c₃]
      field_simp [hm_ne, hrpow_ne]
      linarith
    refine ⟨c₁, c₂, c₃, hc₁, hc₃, hκ_sol, fun s hs ↦ ?_⟩
    have hτ_eq : frenetTorsion α s = (c₁ * s + c₂) * frenetCurvature α s :=
      (div_eq_iff (hκ s hs).ne').mp (haff s hs)
    rw [hτ_eq, hκ_sol s hs]
    ring
  · refine ⟨?_, ?_⟩
    · exact (isSlantHelixOn_Ioo_iff_geodesicCurvature_const hab hα hunit hκ).mpr
        ⟨c₁ / c₃, geodesicCurvature_of_curvature_torsion_eq hc₁ hc₃ hκ_eq hτ_eq⟩
    · refine (isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine hab
        (hα.of_le (by norm_num)) hunit hκ).mpr ⟨c₁, c₂, hc₁, fun s hs ↦ ?_⟩
      have hpos : 0 < 1 + (c₁ * s + c₂) ^ 2 := by positivity
      have hrpow_ne : (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
        (rpow_three_halves_pos hpos).ne'
      rw [hτ_eq s hs, hκ_eq s hs]
      field_simp [hc₃.ne', hrpow_ne]

/-- **Theorem 3 (forward direction for rectifying slant helices)**: if $\alpha$ is a $C^4$
unit-speed rectifying slant helix on $(a, b)$ ($a < b$) with $\kappa_\alpha > 0$, then its
curvature and torsion have the canonical form of Theorem 3 with $c_1 \neq 0$, $c_2 \in \mathbb{R}$,
and $c_3 > 0$. -/
theorem IsRectifyingSlantHelixOn.curvature_torsion_eq_Ioo {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (h : IsRectifyingSlantHelixOn α (Ioo a b)) :
    ∃ c₁ c₂ c₃ : ℝ, c₁ ≠ 0 ∧ 0 < c₃ ∧
      (∀ s ∈ Ioo a b,
        frenetCurvature α s = c₃ / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) ∧
      (∀ s ∈ Ioo a b,
        frenetTorsion α s = c₃ * (c₁ * s + c₂) / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) :=
  (isCongruentToRectifyingSlantHelixOn_Ioo_iff hab hα hunit hκ).mp
    h.isCongruentToRectifyingSlantHelixOn

/-! ### Theorem 4: Curvature and Torsion in Terms of the Slant Angle $\theta$ -/

/-- **Theorem 4 (Altunkaya–Aksoyak–Kula–Aytekin)**: let $\alpha : \mathbb{R} \to \mathbb{R}^3$ be
a $C^3$ unit-speed space curve on $(a, b)$ ($a < b$) with $\kappa_\alpha > 0$ whose ratio
$\tau_\alpha(s) / \kappa_\alpha(s) = c_1 s + c_2$ ($c_1 \neq 0$) and whose principal normal vector
field $N_\alpha(s)$ makes a constant angle $\theta$ with a unit vector $u \in \mathbb{R}^3$. Then
$\cos \theta \neq 0$, $\sin \theta \neq 0$, and for all $s \in (a, b)$,
$$\kappa_\alpha(s) = \frac{|c_1 \tan \theta|}{((c_1 s + c_2)^2 + 1)^{3/2}}, \qquad
  \tau_\alpha(s) = \frac{|c_1 \tan \theta| (c_1 s + c_2)}{((c_1 s + c_2)^2 + 1)^{3/2}}.$$ -/
theorem curvature_torsion_eq_tan_of_rectifying_slantHelixWithAngle_Ioo {α : ℝ → ℝ³}
    {a b c₁ c₂ θ : ℝ} (hab : a < b) (hc₁ : c₁ ≠ 0)
    (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (haff : ∀ s ∈ Ioo a b, frenetTorsion α s / frenetCurvature α s = c₁ * s + c₂)
    (hangle : IsSlantHelixWithAngleOn α (Ioo a b) θ) :
    Real.cos θ ≠ 0 ∧ Real.sin θ ≠ 0 ∧
      (∀ s ∈ Ioo a b,
        frenetCurvature α s = |c₁ * Real.tan θ| / ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2)) ∧
      (∀ s ∈ Ioo a b,
        frenetTorsion α s =
          |c₁ * Real.tan θ| * (c₁ * s + c₂) / ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2)) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  rcases isSlantHelixWithAngleOn_iff.mp hangle with ⟨u, hu1, hc⟩
  let f : ℝ → ℝ := fun s ↦ c₁ * s + c₂
  have hrel : ∀ s ∈ Ioo a b, ⟪curveTangent α s, u⟫ = f s * ⟪curveBinormal α s, u⟫ :=
    fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hαs := hα.contDiffAt (hopen.mem_nhds hs)
      have hNs := hasDerivAt_principalNormal hαs hregs haccs
      have hin : HasDerivAt (fun q ↦ ⟪principalNormal α q, u⟫)
          (-(‖deriv α s‖ * frenetCurvature α s) * ⟪curveTangent α s, u⟫ +
            (‖deriv α s‖ * frenetTorsion α s) * ⟪curveBinormal α s, u⟫) s := by
        simpa [inner_add_left, real_inner_smul_left] using hNs.inner ℝ (hasDerivAt_const s u)
      have h0 := hin.unique ((hasDerivAt_const s (Real.cos θ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hc))
      rw [hunit s hs, one_mul, one_mul] at h0
      have hτ : frenetTorsion α s = f s * frenetCurvature α s :=
        (div_eq_iff (hκ s hs).ne').mp (haff s hs)
      rw [hτ] at h0
      have hκs : frenetCurvature α s ≠ 0 := (hκ s hs).ne'
      have hfac :
          frenetCurvature α s * (-⟪curveTangent α s, u⟫ + f s * ⟪curveBinormal α s, u⟫) = 0 := by
        linarith
      have hlin := (mul_eq_zero.mp hfac).resolve_left hκs
      linarith
  have hpyth : ∀ s ∈ Ioo a b,
      (f s ^ 2 + 1) * ⟪curveBinormal α s, u⟫ ^ 2 + Real.cos θ ^ 2 = 1 := fun s hs ↦ by
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hf_frame := isRightHandedFrame3_frenetFrame hregs haccs
    have hu_exp := hf_frame.eq_inner_smul_add u
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu1, one_pow]
    rw [← real_inner_self_eq_norm_sq] at h1
    nth_rw 1 [hu_exp] at h1
    nth_rw 2 [hu_exp] at h1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_principalNormal_curveTangent, inner_principalNormal_curveBinormal,
      real_inner_self_eq_norm_sq, norm_principalNormal haccs] at h1
    rw [hrel s hs, hc s hs] at h1
    linarith
  have hsin_sq : ∀ s ∈ Ioo a b,
      (f s ^ 2 + 1) * ⟪curveBinormal α s, u⟫ ^ 2 = Real.sin θ ^ 2 := fun s hs ↦ by
    have hp := hpyth s hs
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hsin_ne : Real.sin θ ≠ 0 := fun hsin0 ↦ by
    have h0 := hsin_sq t₀ ht₀
    rw [hsin0, zero_pow two_ne_zero] at h0
    have hpos : 0 < f t₀ ^ 2 + 1 := by positivity
    have hB0 : ⟪curveBinormal α t₀, u⟫ = 0 := by
      have := (mul_eq_zero.mp h0).resolve_left hpos.ne'
      exact sq_eq_zero_iff.mp this
    have hT0 : ⟪curveTangent α t₀, u⟫ = 0 := by rw [hrel t₀ ht₀, hB0, mul_zero]
    obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
    have hu_eq : u = Real.cos θ • principalNormal α t₀ := by
      have h := (isRightHandedFrame3_frenetFrame hreg₀ hacc₀).eq_inner_smul_add u
      rw [hT0, hc t₀ ht₀, hB0] at h
      simpa using h
    have hcos_abs : |Real.cos θ| = 1 := by
      have := congrArg (fun x : ℝ³ ↦ ‖x‖) hu_eq
      rw [hu1, norm_smul, norm_principalNormal hacc₀, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    have hNu_all : ∀ s ∈ Ioo a b, principalNormal α s = Real.cos θ • u := fun s hs ↦ by
      obtain ⟨_, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hcs : ⟪principalNormal α s, Real.cos θ • u⟫ = 1 := by
        rw [real_inner_smul_right, hc s hs, ← sq, ← sq_abs, hcos_abs, one_pow]
      have hcs' : ⟪Real.cos θ • u, principalNormal α s⟫ = 1 := by
        rw [real_inner_comm]
        exact hcs
      have hnorm_diff : ‖principalNormal α s - Real.cos θ • u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, norm_principalNormal haccs,
          hcs, hcs', real_inner_self_eq_norm_sq, norm_smul, hu1,
          mul_one, Real.norm_eq_abs, ← sq_abs, hcos_abs]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))
    have hN_deriv0 : HasDerivAt (principalNormal α) 0 t₀ :=
      (hasDerivAt_const t₀ (Real.cos θ • u)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds ht₀) hNu_all)
    have hN_deriv1 := hasDerivAt_principalNormal
      (hα.contDiffAt (hopen.mem_nhds ht₀)) hreg₀ hacc₀
    have heq0 := hN_deriv1.unique hN_deriv0
    have hinnerT := congrArg (fun x : ℝ³ ↦ ⟪x, curveTangent α t₀⟫) heq0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_curveTangent hreg₀, inner_curveBinormal_curveTangent, mul_zero, add_zero,
      inner_zero_left, hunit t₀ ht₀, one_mul] at hinnerT
    linarith [hκ t₀ ht₀]
  have hB_sq : ∀ s ∈ Ioo a b,
      ⟪curveBinormal α s, u⟫ ^ 2 = (Real.sin θ / Real.sqrt (1 + f s ^ 2)) ^ 2 := fun s hs ↦ by
    have h1f : 0 < 1 + f s ^ 2 := by positivity
    have hsq1 : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt h1f.le
    rw [div_pow, hsq1]
    have hp := hsin_sq s hs
    field_simp [h1f.ne']
    linarith
  have hB_cont : ContinuousOn (fun s ↦ ⟪curveBinormal α s, u⟫) (Ioo a b) := fun s hs ↦ by
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hBs := hasDerivAt_curveBinormal
      (hα.contDiffAt (hopen.mem_nhds hs)) hregs haccs
    exact (hBs.inner ℝ (hasDerivAt_const s u)).continuousAt.continuousWithinAt
  have hB_ne : ∀ s ∈ Ioo a b, ⟪curveBinormal α s, u⟫ ≠ 0 := fun s hs h0 ↦ by
    have hsq := hB_sq s hs
    rw [h0, zero_pow two_ne_zero] at hsq
    have hpos : 0 < (Real.sin θ / Real.sqrt (1 + f s ^ 2)) ^ 2 := by
      have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact sq_pos_of_ne_zero (div_ne_zero hsin_ne this.ne')
    linarith
  have hB_sign : (∀ s ∈ Ioo a b, ⟪curveBinormal α s, u⟫ = Real.sin θ / Real.sqrt (1 + f s ^ 2)) ∨
      (∀ s ∈ Ioo a b, ⟪curveBinormal α s, u⟫ = -(Real.sin θ / Real.sqrt (1 + f s ^ 2))) := by
    have hmem_u : ∀ s ∈ Ioo a b, ∀ r ∈ uIcc s t₀, r ∈ Ioo a b := fun s hs r hr ↦ by
      rcases le_total s t₀ with hst | hts
      · rw [uIcc_of_le hst] at hr
        exact ⟨by linarith [hs.1, hr.1], by linarith [ht₀.2, hr.2]⟩
      · rw [uIcc_of_ge hts] at hr
        exact ⟨by linarith [ht₀.1, hr.1], by linarith [hs.2, hr.2]⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hB_sq t₀ ht₀) with hpos0 | hneg0
    · left
      intro s hs
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hB_sq s hs) with hposs | hnegs
      · exact hposs
      · exfalso
        have hopp : ⟪curveBinormal α s, u⟫ * ⟪curveBinormal α t₀, u⟫ < 0 := by
          rw [hnegs, hpos0]
          have hsq_pos : 0 < (Real.sin θ / Real.sqrt (1 + f s ^ 2)) *
              (Real.sin θ / Real.sqrt (1 + f t₀ ^ 2)) := by
            have h1 : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
            have h2 : 0 < Real.sqrt (1 + f t₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
            rw [div_mul_div_comm, ← sq]
            exact div_pos (sq_pos_of_ne_zero hsin_ne) (mul_pos h1 h2)
          linarith
        have hmem0 : (0 : ℝ) ∈ uIcc ⟪curveBinormal α s, u⟫ ⟪curveBinormal α t₀, u⟫ := by
          rcases lt_trichotomy ⟪curveBinormal α s, u⟫ 0 with hs_lt | hs0 | hs_gt
          · have ht_gt : 0 < ⟪curveBinormal α t₀, u⟫ := by nlinarith
            exact Set.mem_uIcc.mpr (Or.inl ⟨hs_lt.le, ht_gt.le⟩)
          · exact absurd hs0 (hB_ne s hs)
          · have ht_lt : ⟪curveBinormal α t₀, u⟫ < 0 := by nlinarith
            exact Set.mem_uIcc.mpr (Or.inr ⟨ht_lt.le, hs_gt.le⟩)
        have hivt := intermediate_value_uIcc (a := s) (b := t₀)
          (fun r hr ↦ (hB_cont r (hmem_u s hs r hr)).mono (fun x hx ↦ hmem_u s hs x hx))
        obtain ⟨r, hr_u, hr0⟩ := hivt hmem0
        exact hB_ne r (hmem_u s hs r hr_u) hr0
    · right
      intro s hs
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hB_sq s hs) with hposs | hnegs
      · exfalso
        have hopp : ⟪curveBinormal α s, u⟫ * ⟪curveBinormal α t₀, u⟫ < 0 := by
          rw [hposs, hneg0]
          have hsq_pos : 0 < (Real.sin θ / Real.sqrt (1 + f s ^ 2)) *
              (Real.sin θ / Real.sqrt (1 + f t₀ ^ 2)) := by
            have h1 : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
            have h2 : 0 < Real.sqrt (1 + f t₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
            rw [div_mul_div_comm, ← sq]
            exact div_pos (sq_pos_of_ne_zero hsin_ne) (mul_pos h1 h2)
          linarith
        have hmem0 : (0 : ℝ) ∈ uIcc ⟪curveBinormal α s, u⟫ ⟪curveBinormal α t₀, u⟫ := by
          rcases lt_trichotomy ⟪curveBinormal α s, u⟫ 0 with hs_lt | hs0 | hs_gt
          · have ht_gt : 0 < ⟪curveBinormal α t₀, u⟫ := by nlinarith
            exact Set.mem_uIcc.mpr (Or.inl ⟨hs_lt.le, ht_gt.le⟩)
          · exact absurd hs0 (hB_ne s hs)
          · have ht_lt : ⟪curveBinormal α t₀, u⟫ < 0 := by nlinarith
            exact Set.mem_uIcc.mpr (Or.inr ⟨ht_lt.le, hs_gt.le⟩)
        have hivt := intermediate_value_uIcc (a := s) (b := t₀)
          (fun r hr ↦ (hB_cont r (hmem_u s hs r hr)).mono (fun x hx ↦ hmem_u s hs x hx))
        obtain ⟨r, hr_u, hr0⟩ := hivt hmem0
        exact hB_ne r (hmem_u s hs r hr_u) hr0
      · exact hnegs
  have hdiff_rel : ∀ s ∈ Ioo a b,
      frenetCurvature α s * Real.cos θ * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)) =
        c₁ * Real.sin θ ∨
      frenetCurvature α s * Real.cos θ * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)) =
        -(c₁ * Real.sin θ) := fun s hs ↦ by
    obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hTs := (hasDerivAt_curveTangent
      ((hα.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) hregs).inner ℝ
      (hasDerivAt_const s u)
    simp only [inner_zero_right, real_inner_smul_left, hunit s hs, one_mul, hc s hs] at hTs
    have hfs : HasDerivAt f c₁ s := by
      simpa [f] using ((hasDerivAt_id s).const_mul c₁).add_const c₂
    have hden : (1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2) ≠ 0 := by
      have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    rcases hB_sign with hB_pos | hB_neg
    · left
      have hrhs := (hasDerivAt_div_sqrt_one_add_sq hfs).const_mul (Real.sin θ)
      have hev : (fun q ↦ ⟪curveTangent α q, u⟫) =ᶠ[nhds s]
          fun q ↦ Real.sin θ * (f q / Real.sqrt (1 + f q ^ 2)) := by
        filter_upwards [hopen.mem_nhds hs] with q hq
        rw [hrel q hq, hB_pos q hq]
        ring
      have heq_deriv := hTs.unique (hrhs.congr_of_eventuallyEq hev)
      field_simp [hden] at heq_deriv
      linarith
    · right
      have hrhs := ((hasDerivAt_div_sqrt_one_add_sq hfs).const_mul (Real.sin θ)).neg
      have hev : (fun q ↦ ⟪curveTangent α q, u⟫) =ᶠ[nhds s]
          fun q ↦ -(Real.sin θ * (f q / Real.sqrt (1 + f q ^ 2))) := by
        filter_upwards [hopen.mem_nhds hs] with q hq
        rw [hrel q hq, hB_neg q hq]
        ring
      have heq_deriv := hTs.unique (hrhs.congr_of_eventuallyEq hev)
      field_simp [hden] at heq_deriv
      linarith
  have hcos_ne : Real.cos θ ≠ 0 := fun hcos0 ↦ by
    rcases hdiff_rel t₀ ht₀ with h1 | h2
    · rw [hcos0, mul_zero, zero_mul] at h1
      exact mul_ne_zero hc₁ hsin_ne h1.symm
    · rw [hcos0, mul_zero, zero_mul] at h2
      have h0 : c₁ * Real.sin θ = 0 := by linarith
      exact mul_ne_zero hc₁ hsin_ne h0
  have hκ_eq : ∀ s ∈ Ioo a b,
      frenetCurvature α s = |c₁ * Real.tan θ| / ((c₁ * s + c₂) ^ 2 + 1) ^ ((3 : ℝ) / 2) :=
    fun s hs ↦ by
      have hpos : 0 < (c₁ * s + c₂) ^ 2 + 1 := by positivity
      have hden : ((c₁ * s + c₂) ^ 2 + 1) * Real.sqrt ((c₁ * s + c₂) ^ 2 + 1) ≠ 0 := by
        have : 0 < Real.sqrt ((c₁ * s + c₂) ^ 2 + 1) := Real.sqrt_pos.mpr hpos
        positivity
      have hκ_pos : 0 < frenetCurvature α s := hκ s hs
      have hden_pos : 0 < ((c₁ * s + c₂) ^ 2 + 1) * Real.sqrt ((c₁ * s + c₂) ^ 2 + 1) := by
        have : 0 < Real.sqrt ((c₁ * s + c₂) ^ 2 + 1) := Real.sqrt_pos.mpr hpos
        positivity
      rw [rpow_three_halves_eq_mul_sqrt hpos.le, Real.tan_eq_sin_div_cos, ← mul_div_assoc]
      have h1f_eq : 1 + f s ^ 2 = (c₁ * s + c₂) ^ 2 + 1 := by dsimp [f]; ring
      rcases hdiff_rel s hs with h1 | h2
      · rw [h1f_eq] at h1
        have hquot : frenetCurvature α s =
            (c₁ * Real.sin θ / Real.cos θ) /
              (((c₁ * s + c₂) ^ 2 + 1) * Real.sqrt ((c₁ * s + c₂) ^ 2 + 1)) := by
          field_simp [hcos_ne, hden]
          linarith
        have hnonneg : 0 ≤ c₁ * Real.sin θ / Real.cos θ := by
          by_contra hlt
          push Not at hlt
          have hneg : frenetCurvature α s < 0 := by
            rw [hquot]
            exact div_neg_of_neg_of_pos hlt hden_pos
          linarith
        rw [hquot, abs_of_nonneg hnonneg]
      · rw [h1f_eq] at h2
        have hquot : frenetCurvature α s =
            -(c₁ * Real.sin θ / Real.cos θ) /
              (((c₁ * s + c₂) ^ 2 + 1) * Real.sqrt ((c₁ * s + c₂) ^ 2 + 1)) := by
          field_simp [hcos_ne, hden]
          linarith
        have hnonpos : c₁ * Real.sin θ / Real.cos θ ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hneg : frenetCurvature α s < 0 := by
            rw [hquot]
            exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hgt) hden_pos
          linarith
        rw [hquot, abs_of_nonpos hnonpos]
  refine ⟨hcos_ne, hsin_ne, hκ_eq, fun s hs ↦ ?_⟩
  have hτ_eq : frenetTorsion α s = (c₁ * s + c₂) * frenetCurvature α s :=
    (div_eq_iff (hκ s hs).ne').mp (haff s hs)
  rw [hτ_eq, hκ_eq s hs]
  ring

/-! ### Theorem 5: Second-Order Linear Vector ODE for $v = N_\alpha' / \kappa_\alpha$ -/

/-- The rescaled principal-normal derivative vector field
$$v_\alpha(s) = \frac{1}{\kappa_\alpha(s)} N_\alpha'(s)$$
associated to a space curve $\alpha : \mathbb{R} \to \mathbb{R}^3$. -/
noncomputable def principalNormalDivCurvature (α : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  (frenetCurvature α s)⁻¹ • deriv (principalNormal α) s

/-- Definitional unfolding of `principalNormalDivCurvature`. -/
lemma principalNormalDivCurvature_def (α : ℝ → ℝ³) (s : ℝ) :
    principalNormalDivCurvature α s =
      (frenetCurvature α s)⁻¹ • deriv (principalNormal α) s := by
  rfl

/-- For a unit-speed curve $\alpha$ with $\kappa_\alpha(s) > 0$ and
$\tau_\alpha(s) / \kappa_\alpha(s) = f(s)$, the vector
$v_\alpha(s) = N_\alpha'(s) / \kappa_\alpha(s)$ equals $-T_\alpha(s) + f(s) B_\alpha(s)$. -/
theorem principalNormalDivCurvature_eq_neg_tangent_add_binormal {α : ℝ → ℝ³} {s f : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hunit : ‖deriv α s‖ = 1)
    (hκ : 0 < frenetCurvature α s) (hτ : frenetTorsion α s / frenetCurvature α s = f) :
    principalNormalDivCurvature α s = -curveTangent α s + f • curveBinormal α s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hN := deriv_principalNormal hα hreg hacc
  rw [hunit, one_mul, one_mul] at hN
  have hτ_eq : frenetTorsion α s = f * frenetCurvature α s := (div_eq_iff hκ.ne').mp hτ
  rw [principalNormalDivCurvature_def, hN, hτ_eq]
  have hκ_ne : frenetCurvature α s ≠ 0 := hκ.ne'
  calc (frenetCurvature α s)⁻¹ •
        (-frenetCurvature α s • curveTangent α s +
          (f * frenetCurvature α s) • curveBinormal α s)
      = (-((frenetCurvature α s)⁻¹ * frenetCurvature α s)) • curveTangent α s +
          ((frenetCurvature α s)⁻¹ * (f * frenetCurvature α s)) • curveBinormal α s := by
        module
    _ = -curveTangent α s + f • curveBinormal α s := by
        have h1 : (frenetCurvature α s)⁻¹ * frenetCurvature α s = 1 := inv_mul_cancel₀ hκ_ne
        have h2 : (frenetCurvature α s)⁻¹ * (f * frenetCurvature α s) = f := by
          field_simp [hκ_ne]
        rw [h1, h2, neg_one_smul]

/-- **Theorem 5 (Altunkaya–Aksoyak–Kula–Aytekin)**: for a $C^3$ unit-speed space curve
$\alpha : \mathbb{R} \to \mathbb{R}^3$ on $(a, b)$ ($a < b$) whose curvature and torsion satisfy
$$\kappa_\alpha(s) = \frac{|c_1 \tan \theta|}{(1 + (c_1 s + c_2)^2)^{3/2}}, \qquad
  \tau_\alpha(s) = \frac{|c_1 \tan \theta| (c_1 s + c_2)}{(1 + (c_1 s + c_2)^2)^{3/2}}$$
with $c_1 \tan \theta \neq 0$, the vector field $v_\alpha = N_\alpha' / \kappa_\alpha$ is twice
differentiable on $(a, b)$ and satisfies the linear second-order vector differential equation
$$v_\alpha''(s) + \frac{(c_1 \tan \theta)^2}{(1 + (c_1 s + c_2)^2)^2} v_\alpha(s) = 0$$
for all $s \in (a, b)$. -/
theorem hasDerivAt_second_principalNormalDivCurvature_of_rectifyingSlantHelix
    {α : ℝ → ℝ³} {a b c₁ c₂ θ : ℝ} (hct : c₁ * Real.tan θ ≠ 0)
    (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1)
    (hκ : ∀ s ∈ Ioo a b,
      frenetCurvature α s = |c₁ * Real.tan θ| / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2))
    (hτ : ∀ s ∈ Ioo a b,
      frenetTorsion α s =
        |c₁ * Real.tan θ| * (c₁ * s + c₂) / (1 + (c₁ * s + c₂) ^ 2) ^ ((3 : ℝ) / 2)) :
    ∀ s ∈ Ioo a b,
      HasDerivAt (principalNormalDivCurvature α) (deriv (principalNormalDivCurvature α) s) s ∧
      HasDerivAt (deriv (principalNormalDivCurvature α))
        (-((c₁ * Real.tan θ) ^ 2 / (1 + (c₁ * s + c₂) ^ 2) ^ 2) •
          principalNormalDivCurvature α s) s := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let f : ℝ → ℝ := fun s ↦ c₁ * s + c₂
  let g : ℝ → ℝ := fun s ↦ |c₁ * Real.tan θ| / Real.sqrt (1 + f s ^ 2)
  have hκ_pos : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s := fun s hs ↦ by
    rw [hκ s hs]
    exact div_pos (abs_pos.mpr hct) (rpow_three_halves_pos (by positivity))
  have haff : ∀ s ∈ Ioo a b, frenetTorsion α s / frenetCurvature α s = f s := fun s hs ↦ by
    have hpos : 0 < 1 + f s ^ 2 := by positivity
    have hrpow : (1 + f s ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (rpow_three_halves_pos hpos).ne'
    rw [hτ s hs, hκ s hs]
    change |c₁ * Real.tan θ| * f s / (1 + f s ^ 2) ^ ((3 : ℝ) / 2) /
      (|c₁ * Real.tan θ| / (1 + f s ^ 2) ^ ((3 : ℝ) / 2)) = f s
    field_simp [abs_ne_zero.mpr hct, hrpow]
  have hv_eq : ∀ s ∈ Ioo a b,
      principalNormalDivCurvature α s = -curveTangent α s + f s • curveBinormal α s :=
    fun s hs ↦ principalNormalDivCurvature_eq_neg_tangent_add_binormal
      (hα.contDiffAt (hopen.mem_nhds hs)) (hunit s hs) (hκ_pos s hs) (haff s hs)
  have hg_rel : ∀ s ∈ Ioo a b, frenetCurvature α s * (1 + f s ^ 2) = g s := fun s hs ↦ by
    have hpos : 0 < 1 + f s ^ 2 := by positivity
    have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    rw [hκ s hs]
    change (|c₁ * Real.tan θ| / (1 + f s ^ 2) ^ ((3 : ℝ) / 2)) * (1 + f s ^ 2) =
      |c₁ * Real.tan θ| / Real.sqrt (1 + f s ^ 2)
    rw [rpow_three_halves_eq_mul_sqrt hpos.le]
    field_simp [hrt]
  have hv1_has : ∀ s ∈ Ioo a b,
      HasDerivAt (principalNormalDivCurvature α)
        (c₁ • curveBinormal α s - g s • principalNormal α s) s := fun s hs ↦ by
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ_pos s hs)
    have hαs := hα.contDiffAt (hopen.mem_nhds hs)
    have hTs := (hasDerivAt_curveTangent (hαs.of_le (by norm_num)) hregs).neg
    have hBs := hasDerivAt_curveBinormal hαs hregs haccs
    rw [hunit s hs, one_mul] at hTs hBs
    have hfs : HasDerivAt f c₁ s := by
      simpa [f] using ((hasDerivAt_id s).const_mul c₁).add_const c₂
    have hτs : frenetTorsion α s = f s * frenetCurvature α s :=
      (div_eq_iff (hκ_pos s hs).ne').mp (haff s hs)
    have hcomb := hTs.add (hfs.smul hBs)
    have hev : principalNormalDivCurvature α =ᶠ[nhds s]
        (-curveTangent α + f • curveBinormal α) := by
      filter_upwards [hopen.mem_nhds hs] with q hq
      exact hv_eq q hq
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hτs, ← hg_rel s hs]
    have hcoeff :
        -(frenetCurvature α s) + f s * -(f s * frenetCurvature α s) =
          -(frenetCurvature α s * (1 + f s ^ 2)) := by ring
    calc -(frenetCurvature α s • principalNormal α s) +
          (f s • (-(f s * frenetCurvature α s) • principalNormal α s) + c₁ • curveBinormal α s)
        = c₁ • curveBinormal α s +
            (-(frenetCurvature α s) + f s * -(f s * frenetCurvature α s)) •
              principalNormal α s := by module
      _ = c₁ • curveBinormal α s - (frenetCurvature α s * (1 + f s ^ 2)) • principalNormal α s := by
          rw [hcoeff, neg_smul, sub_eq_add_neg]
  intro s hs
  refine ⟨(hv1_has s hs).differentiableAt.hasDerivAt, ?_⟩
  obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ_pos s hs)
  have hαs := hα.contDiffAt (hopen.mem_nhds hs)
  have hfs : HasDerivAt f c₁ s := by
    simpa [f] using ((hasDerivAt_id s).const_mul c₁).add_const c₂
  have hgs : HasDerivAt g (-(c₁ * f s * frenetCurvature α s)) s := by
    have h1 := (hasDerivAt_inv_sqrt_one_add_sq hfs).const_mul |c₁ * Real.tan θ|
    refine (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ (div_eq_mul_inv |c₁ * Real.tan θ| _).symm)).congr_deriv
      ?_
    have hpos : 0 < 1 + f s ^ 2 := by positivity
    rw [hκ s hs]
    change |c₁ * Real.tan θ| * (-(f s * c₁) / ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) =
      -(c₁ * f s * (|c₁ * Real.tan θ| / (1 + f s ^ 2) ^ ((3 : ℝ) / 2)))
    rw [rpow_three_halves_eq_mul_sqrt hpos.le]
    ring
  have hBs := (hasDerivAt_curveBinormal hαs hregs haccs).const_smul c₁
  have hNs := hasDerivAt_principalNormal hαs hregs haccs
  simp only [hunit s hs, one_mul] at hBs hNs
  have hτs : frenetTorsion α s = f s * frenetCurvature α s :=
    (div_eq_iff (hκ_pos s hs).ne').mp (haff s hs)
  have h2 := hBs.sub (hgs.smul hNs)
  have hev2 : deriv (principalNormalDivCurvature α) =ᶠ[nhds s]
      (c₁ • curveBinormal α - g • principalNormal α) := by
    filter_upwards [hopen.mem_nhds hs] with q hq
    exact (hv1_has q hq).deriv
  refine (h2.congr_of_eventuallyEq hev2).congr_deriv ?_
  rw [hτs, hv_eq s hs]
  have hpos : 0 < 1 + f s ^ 2 := by positivity
  have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt hpos.le
  have hcoeff_prod : g s * frenetCurvature α s = (c₁ * Real.tan θ) ^ 2 / (1 + f s ^ 2) ^ 2 := by
    dsimp [g]
    rw [hκ s hs]
    change (|c₁ * Real.tan θ| / Real.sqrt (1 + f s ^ 2)) *
      (|c₁ * Real.tan θ| / (1 + f s ^ 2) ^ ((3 : ℝ) / 2)) =
      (c₁ * Real.tan θ) ^ 2 / (1 + f s ^ 2) ^ 2
    rw [rpow_three_halves_eq_mul_sqrt hpos.le, div_mul_div_comm, ← sq, sq_abs]
    have hden_eq : Real.sqrt (1 + f s ^ 2) * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)) =
        (1 + f s ^ 2) ^ 2 := by
      calc Real.sqrt (1 + f s ^ 2) * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))
          = (1 + f s ^ 2) * (Real.sqrt (1 + f s ^ 2) ^ 2) := by ring
        _ = (1 + f s ^ 2) ^ 2 := by rw [hsq]; ring
    rw [hden_eq]
  calc c₁ • (-(f s * frenetCurvature α s) • principalNormal α s) -
        (g s • (-frenetCurvature α s • curveTangent α s +
            (f s * frenetCurvature α s) • curveBinormal α s) +
          -(c₁ * f s * frenetCurvature α s) • principalNormal α s)
      = -(g s * frenetCurvature α s) • (-curveTangent α s + f s • curveBinormal α s) := by
        module
    _ = -((c₁ * Real.tan θ) ^ 2 / (1 + f s ^ 2) ^ 2) •
          (-curveTangent α s + f s • curveBinormal α s) := by
        rw [hcoeff_prod]

end Papers.arxiv_1602_03413
