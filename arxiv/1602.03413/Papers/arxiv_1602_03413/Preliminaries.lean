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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.Lancret

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Slant Helices and Rectifying Curves in Euclidean 3-Space

This module formalizes Section 2 (`Preliminaries`) of Altunkaya, Aksoyak, Kula, and Aytekin,
*On rectifying slant helices in Euclidean 3-space* (`arXiv:1602.03413v2`), on the canonical
Frenet–Serret apparatus of `EuclideanSpace ℝ (Fin 3)` from
`PaperLib.Geometry.DifferentialGeometry.FrenetSerret`:

1. **Slant helices** (`IsSlantHelixOn`, `IsSlantHelixWithAngleOn`): unit-speed space curves whose
   principal normal vector field $N_\gamma(s)$ makes a constant angle with a fixed unit axis
   vector $u \in \mathbb{R}^3$.
2. **Izumiya–Takeuchi characterization** (`isSlantHelixOn_Ioo_iff_geodesicCurvature_const`): a
   $C^4$ unit-speed space curve $\gamma$ on $(a, b)$ with $\kappa_\gamma > 0$ is a slant helix if
   and only if the geodesic curvature $\sigma_\gamma(s)$ of the spherical image of its principal
   normal indicatrix is constant.
3. **Rectifying curves and Chen's characterization** (`IsRectifyingPlaneCurveOn`,
   `IsCongruentToRectifyingCurveOn`,
   `isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine`): a $C^3$ unit-speed
   space curve $\gamma$ on $(a, b)$ with $\kappa_\gamma > 0$ is congruent to a rectifying curve
   (one whose position vector always lies in its rectifying plane) if and only if
   $\tau_\gamma(s) / \kappa_\gamma(s) = c_1 s + c_2$ with $c_1 \neq 0$.

## Main declarations

- `Papers.arxiv_1602_03413.IsSlantHelixOn`, `Papers.arxiv_1602_03413.IsSlantHelixWithAngleOn`:
  slant helix predicates on parameter sets.
- `Papers.arxiv_1602_03413.normalIndicatrixGeodesicCurvature`: geodesic curvature $\sigma_\gamma$
  of the spherical image of the principal normal indicatrix.
- `Papers.arxiv_1602_03413.isSlantHelixOn_Ioo_iff_geodesicCurvature_const`: Izumiya–Takeuchi
  characterization of slant helices.
- `Papers.arxiv_1602_03413.IsRectifyingPlaneCurveOn`,
  `Papers.arxiv_1602_03413.IsCongruentToRectifyingCurveOn`: rectifying plane curves and
  rigid-motion congruence to rectifying curves.
- `Papers.arxiv_1602_03413.isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine`:
  Chen's characterization of rectifying curves.

## Source correspondence

- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:83-85` (Definition 1):
  `IsSlantHelixOn`, `IsSlantHelixWithAngleOn`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:88-94` (Theorem 1):
  `normalIndicatrixGeodesicCurvature`, `isSlantHelixOn_Ioo_iff_geodesicCurvature_const`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:96-100`:
  `IsRectifyingPlaneCurveOn`, `isRectifyingPlaneCurveOn_iff_exists_linear_comb`.
- `On_rectifying_slant_helices_in_Euclidean_3-space.tex:102-108` (Theorem 2):
  `IsCongruentToRectifyingCurveOn`,
  `isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine`.

## Formalization notes

None in Section 2 (`arXiv:1602.03413v2`).
-/

public section

open Set WithLp InnerProductGeometry Matrix
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_1602_03413

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Elementary Calculus and Fractional-Power Helpers -/

private lemma mem_Ioo_of_mem_uIcc {a b s t r : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hr : r ∈ uIcc s t) : r ∈ Ioo a b := by
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hr
    exact ⟨by linarith [hs.1, hr.1], by linarith [ht.2, hr.2]⟩
  · rw [uIcc_of_ge hts] at hr
    exact ⟨by linarith [ht.1, hr.1], by linarith [hs.2, hr.2]⟩

private lemma eq_of_hasDerivAt_zero_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℝ} {f : ℝ → G} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
  rw [hsplit, Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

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

private lemma differentiableAt_cross_deriv_deriv {γ : ℝ → ℝ³} {s : ℝ}
    (hd1 : ContDiffAt ℝ 2 (deriv γ) s) (hd2 : ContDiffAt ℝ 2 (deriv (deriv γ)) s) :
    DifferentiableAt ℝ
      (fun t ↦ (toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t)) : ℝ³)) s := by
  refine (hasDerivAt_vec3
    ((((contDiffAt_euclidean.mp hd1 1).mul (contDiffAt_euclidean.mp hd2 2)).sub
      ((contDiffAt_euclidean.mp hd1 2).mul (contDiffAt_euclidean.mp hd2 1))).differentiableAt
      (by norm_num)).hasDerivAt
    ((((contDiffAt_euclidean.mp hd1 2).mul (contDiffAt_euclidean.mp hd2 0)).sub
      ((contDiffAt_euclidean.mp hd1 0).mul (contDiffAt_euclidean.mp hd2 2))).differentiableAt
      (by norm_num)).hasDerivAt
    ((((contDiffAt_euclidean.mp hd1 0).mul (contDiffAt_euclidean.mp hd2 1)).sub
      ((contDiffAt_euclidean.mp hd1 1).mul (contDiffAt_euclidean.mp hd2 0))).differentiableAt
      (by norm_num)).hasDerivAt).differentiableAt

private lemma differentiableOn_frenetCurvature_Ioo {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ s) :
    DifferentiableOn ℝ (frenetCurvature γ) (Ioo a b) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  intro s hs
  have hγs : ContDiffAt ℝ 4 γ s := hγ.contDiffAt (hopen.mem_nhds hs)
  have hd1 : ContDiffAt ℝ 3 (deriv γ) s := hγs.derivWithin (m := 3) (by norm_num)
  have hd2 : ContDiffAt ℝ 2 (deriv (deriv γ)) s := hd1.derivWithin (m := 2) (by norm_num)
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  let W : ℝ → ℝ³ := fun t ↦ toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))
  have hW_diff : DifferentiableAt ℝ W s :=
    differentiableAt_cross_deriv_deriv (hd1.of_le (by norm_num)) hd2
  have hW0 : W s ≠ 0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have hnormW : DifferentiableAt ℝ (fun t ↦ ‖W t‖) s :=
    hW_diff.norm ℝ hW0
  have hnormd1 : DifferentiableAt ℝ (fun t ↦ ‖deriv γ t‖ ^ 3) s :=
    ((hd1.differentiableAt (by norm_num)).norm ℝ hreg).pow 3
  have heq : frenetCurvature γ = fun t ↦ ‖W t‖ / ‖deriv γ t‖ ^ 3 :=
    funext fun t ↦ frenetCurvature_eq_norm_crossProduct_div γ t
  rw [heq]
  exact (hnormW.div hnormd1 (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))).differentiableWithinAt

private lemma differentiableOn_frenetTorsion_Ioo {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ s) :
    DifferentiableOn ℝ (frenetTorsion γ) (Ioo a b) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  intro s hs
  have hγs : ContDiffAt ℝ 4 γ s := hγ.contDiffAt (hopen.mem_nhds hs)
  have hd1 : ContDiffAt ℝ 3 (deriv γ) s := hγs.derivWithin (m := 3) (by norm_num)
  have hd2 : ContDiffAt ℝ 2 (deriv (deriv γ)) s := hd1.derivWithin (m := 2) (by norm_num)
  have hd3 : ContDiffAt ℝ 1 (deriv (deriv (deriv γ))) s := hd2.derivWithin (m := 1) (by norm_num)
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  let W : ℝ → ℝ³ := fun t ↦ toLp 2 (ofLp (deriv γ t) ⨯₃ ofLp (deriv (deriv γ) t))
  have hW_diff : DifferentiableAt ℝ W s :=
    differentiableAt_cross_deriv_deriv (hd1.of_le (by norm_num)) hd2
  have hW0 : W s ≠ 0 := (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have hnum : DifferentiableAt ℝ (fun t ↦ ⟪W t, deriv (deriv (deriv γ)) t⟫) s :=
    hW_diff.inner ℝ (hd3.differentiableAt one_ne_zero)
  have hden : DifferentiableAt ℝ (fun t ↦ ‖W t‖ ^ 2) s :=
    (hW_diff.norm ℝ hW0).pow 2
  have hev : frenetTorsion γ =ᶠ[nhds s]
      fun t ↦ ⟪W t, deriv (deriv (deriv γ)) t⟫ / ‖W t‖ ^ 2 := by
    have hκ_cont : ContinuousAt (frenetCurvature γ) s :=
      (differentiableOn_frenetCurvature_Ioo hγ hκ s hs).continuousWithinAt.continuousAt
        (hopen.mem_nhds hs)
    filter_upwards [hopen.mem_nhds hs,
      hκ_cont.eventually (lt_mem_nhds (hκ s hs))] with t ht htκ
    obtain ⟨htreg, htacc⟩ := frenetCurvature_pos_iff.mp htκ
    exact frenetTorsion_eq_inner_crossProduct_div
      ((hγ.contDiffAt (hopen.mem_nhds ht)).of_le (by norm_num)) htreg htacc
  exact (hev.differentiableAt_iff.mpr
    (hnum.div hden (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0)))).differentiableWithinAt

private lemma differentiableOn_torsion_div_curvature_Ioo {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ s) :
    DifferentiableOn ℝ (fun t ↦ frenetTorsion γ t / frenetCurvature γ t) (Ioo a b) :=
  (differentiableOn_frenetTorsion_Ioo hγ hκ).div
    (differentiableOn_frenetCurvature_Ioo hγ hκ)
    (fun s hs ↦ (hκ s hs).ne')

/-! ### Slant Helices and Izumiya–Takeuchi Characterization -/

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a *slant helix* on a parameter set
$I \subseteq \mathbb{R}$ if there exist a fixed unit axis vector $u \in \mathbb{R}^3$
($\|u\| = 1$) and a constant $c \in \mathbb{R}$ such that $\langle N_\gamma(s), u \rangle = c$
for all $s \in I$. -/
def IsSlantHelixOn (γ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ I, ⟪principalNormal γ s, u⟫ = c

/-- Definitional unfolding of `IsSlantHelixOn`. -/
lemma isSlantHelixOn_def (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsSlantHelixOn γ I =
      (∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ I, ⟪principalNormal γ s, u⟫ = c) := by
  rfl

/-- Logical characterization of `IsSlantHelixOn`. -/
@[simp, grind =]
lemma isSlantHelixOn_iff {γ : ℝ → ℝ³} {I : Set ℝ} :
    IsSlantHelixOn γ I ↔
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ I, ⟪principalNormal γ s, u⟫ = c := by
  rfl

/-- Restriction of a slant helix to a subset of parameters remains a slant helix. -/
theorem IsSlantHelixOn.mono {γ : ℝ → ℝ³} {I₁ I₂ : Set ℝ}
    (h : IsSlantHelixOn γ I₂) (hsub : I₁ ⊆ I₂) : IsSlantHelixOn γ I₁ := by
  rcases h with ⟨u, hu, c, hc⟩
  exact ⟨u, hu, c, fun s hs ↦ hc s (hsub hs)⟩

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is a *slant helix with constant angle*
$\theta \in \mathbb{R}$ on $I \subseteq \mathbb{R}$ if there exists a unit vector
$u \in \mathbb{R}^3$ ($\|u\| = 1$) such that $\langle N_\gamma(s), u \rangle = \cos \theta$ for
all $s \in I$. -/
def IsSlantHelixWithAngleOn (γ : ℝ → ℝ³) (I : Set ℝ) (θ : ℝ) : Prop :=
  ∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ s ∈ I, ⟪principalNormal γ s, u⟫ = Real.cos θ

/-- Definitional unfolding of `IsSlantHelixWithAngleOn`. -/
lemma isSlantHelixWithAngleOn_def (γ : ℝ → ℝ³) (I : Set ℝ) (θ : ℝ) :
    IsSlantHelixWithAngleOn γ I θ =
      (∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ s ∈ I, ⟪principalNormal γ s, u⟫ = Real.cos θ) := by
  rfl

/-- Logical characterization of `IsSlantHelixWithAngleOn`. -/
@[simp, grind =]
lemma isSlantHelixWithAngleOn_iff {γ : ℝ → ℝ³} {I : Set ℝ} {θ : ℝ} :
    IsSlantHelixWithAngleOn γ I θ ↔
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∀ s ∈ I, ⟪principalNormal γ s, u⟫ = Real.cos θ := by
  rfl

/-- A slant helix with constant angle $\theta$ is in particular a slant helix. -/
theorem IsSlantHelixWithAngleOn.isSlantHelixOn {γ : ℝ → ℝ³} {I : Set ℝ} {θ : ℝ}
    (h : IsSlantHelixWithAngleOn γ I θ) : IsSlantHelixOn γ I := by
  rcases h with ⟨u, hu, hθ⟩
  exact ⟨u, hu, Real.cos θ, hθ⟩

/-- Every slant helix on $I$ makes a constant angle $\theta = \arccos c$ with its axis. -/
theorem IsSlantHelixOn.exists_angle {γ : ℝ → ℝ³} {I : Set ℝ} (hI : I.Nonempty)
    (h : IsSlantHelixOn γ I) : ∃ θ : ℝ, IsSlantHelixWithAngleOn γ I θ := by
  rcases h with ⟨u, hu, c, hc⟩
  rcases hI with ⟨s₀, hs₀⟩
  have hle : |c| ≤ 1 := by
    rw [← hc s₀ hs₀]
    calc |⟪principalNormal γ s₀, u⟫| ≤ ‖principalNormal γ s₀‖ * ‖u‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := by
          gcongr
          · rw [principalNormal_def]
            by_cases ha : curveNormalAccel γ s₀ = 0
            · simp [ha]
            · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
          · exact hu.le
      _ = 1 := mul_one 1
  obtain ⟨hc1, hc2⟩ := abs_le.mp hle
  refine ⟨Real.arccos c, u, hu, fun s hs ↦ ?_⟩
  rw [hc s hs, Real.cos_arccos hc1 hc2]

/-- The geodesic curvature of the spherical image of the principal normal indicatrix of a space
curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $s \in \mathbb{R}$:
$$\sigma_\gamma(s) = \frac{\kappa_\gamma(s)^2}{(\kappa_\gamma(s)^2 + \tau_\gamma(s)^2)^{3/2}}
\left(\frac{\tau_\gamma}{\kappa_\gamma}\right)'(s).$$ -/
noncomputable def normalIndicatrixGeodesicCurvature (γ : ℝ → ℝ³) (s : ℝ) : ℝ :=
  (frenetCurvature γ s ^ 2 /
    ((frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2) ^ ((3 : ℝ) / 2))) *
    deriv (fun t ↦ frenetTorsion γ t / frenetCurvature γ t) s

/-- Definitional unfolding of `normalIndicatrixGeodesicCurvature`. -/
lemma normalIndicatrixGeodesicCurvature_def (γ : ℝ → ℝ³) (s : ℝ) :
    normalIndicatrixGeodesicCurvature γ s =
      (frenetCurvature γ s ^ 2 /
        ((frenetCurvature γ s ^ 2 + frenetTorsion γ s ^ 2) ^ ((3 : ℝ) / 2))) *
        deriv (fun t ↦ frenetTorsion γ t / frenetCurvature γ t) s := by
  rfl

/-- Simplified expression for $\sigma_\gamma(s)$ in terms of $f = \tau_\gamma / \kappa_\gamma$
when $\kappa_\gamma(s) > 0$. -/
theorem normalIndicatrixGeodesicCurvature_eq_deriv_div {γ : ℝ → ℝ³} {s : ℝ}
    (hκ : 0 < frenetCurvature γ s) :
    normalIndicatrixGeodesicCurvature γ s =
      deriv (fun t ↦ frenetTorsion γ t / frenetCurvature γ t) s /
        (frenetCurvature γ s *
          ((1 + (frenetTorsion γ s / frenetCurvature γ s) ^ 2) *
            Real.sqrt (1 + (frenetTorsion γ s / frenetCurvature γ s) ^ 2))) := by
  set κ := frenetCurvature γ s
  set τ := frenetTorsion γ s
  set f := τ / κ
  have hsum_nonneg : 0 ≤ κ ^ 2 + τ ^ 2 := by positivity
  have h1f_nonneg : 0 ≤ 1 + f ^ 2 := by positivity
  have hsum_eq : κ ^ 2 + τ ^ 2 = κ ^ 2 * (1 + f ^ 2) := by
    dsimp [f]
    field_simp [hκ.ne']
  rw [normalIndicatrixGeodesicCurvature_def]
  change (κ ^ 2 / ((κ ^ 2 + τ ^ 2) ^ ((3 : ℝ) / 2))) * _ = _
  rw [rpow_three_halves_eq_mul_sqrt hsum_nonneg, hsum_eq,
    Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le]
  have hden : κ * ((1 + f ^ 2) * Real.sqrt (1 + f ^ 2)) ≠ 0 := by
    have : 0 < Real.sqrt (1 + f ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  field_simp [hκ.ne', hden]

/-- **Izumiya–Takeuchi theorem**: for a $C^4$ unit-speed space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on a nonempty open interval $(a, b)$ ($a < b$) with
$\kappa_\gamma(s) > 0$ for all $s \in (a, b)$, $\gamma$ is a slant helix on $(a, b)$ if and
only if the geodesic curvature $\sigma_\gamma(s)$ of the spherical image of its principal normal
indicatrix is constant on $(a, b)$. -/
theorem isSlantHelixOn_Ioo_iff_geodesicCurvature_const {γ : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 4 γ (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1)
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ s) :
    IsSlantHelixOn γ (Ioo a b) ↔
      ∃ m : ℝ, ∀ s ∈ Ioo a b, normalIndicatrixGeodesicCurvature γ s = m := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let f : ℝ → ℝ := fun s ↦ frenetTorsion γ s / frenetCurvature γ s
  have hf_diff : DifferentiableOn ℝ f (Ioo a b) :=
    differentiableOn_torsion_div_curvature_Ioo hγ hκ
  refine ⟨fun ⟨u, hu1, c, hc⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hrel : ∀ s ∈ Ioo a b,
        ⟪curveTangent γ s, u⟫ = f s * ⟪curveBinormal γ s, u⟫ := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs : ContDiffAt ℝ 3 γ s := (hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)
      have hNs := hasDerivAt_principalNormal hγs hregs haccs
      have hin : HasDerivAt (fun q ↦ ⟪principalNormal γ q, u⟫)
          (-(‖deriv γ s‖ * frenetCurvature γ s) * ⟪curveTangent γ s, u⟫ +
            (‖deriv γ s‖ * frenetTorsion γ s) * ⟪curveBinormal γ s, u⟫) s := by
        simpa [inner_add_left, real_inner_smul_left] using hNs.inner ℝ (hasDerivAt_const s u)
      have h0 := hin.unique ((hasDerivAt_const s c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hc))
      rw [hunit s hs, one_mul, one_mul] at h0
      have hκs : frenetCurvature γ s ≠ 0 := (hκ s hs).ne'
      dsimp [f]
      field_simp [hκs]
      linarith
    have hpyth : ∀ s ∈ Ioo a b,
        (1 + f s ^ 2) * ⟪curveBinormal γ s, u⟫ ^ 2 + c ^ 2 = 1 := fun s hs ↦ by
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
    have hc2_lt : c ^ 2 < 1 := by
      have h0 := hpyth t₀ ht₀
      have hnonneg : 0 ≤ (1 + f t₀ ^ 2) * ⟪curveBinormal γ t₀, u⟫ ^ 2 := by positivity
      by_contra hge
      push Not at hge
      have hB0 : ⟪curveBinormal γ t₀, u⟫ = 0 := by nlinarith
      have hT0 : ⟪curveTangent γ t₀, u⟫ = 0 := by rw [hrel t₀ ht₀, hB0, mul_zero]
      obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
      have hu_eq : u = c • principalNormal γ t₀ := by
        have h := (isRightHandedFrame3_frenetFrame hreg₀ hacc₀).eq_inner_smul_add u
        rw [hT0, hc t₀ ht₀, hB0] at h
        simpa using h
      have hc_abs : |c| = 1 := by
        have := congrArg (fun x : ℝ³ ↦ ‖x‖) hu_eq
        rw [hu1, norm_smul, norm_principalNormal hacc₀, mul_one, Real.norm_eq_abs] at this
        exact this.symm
      have hNu_all : ∀ s ∈ Ioo a b, principalNormal γ s = c • u := fun s hs ↦ by
        obtain ⟨_, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
        have hcs : ⟪principalNormal γ s, c • u⟫ = 1 := by
          rw [real_inner_smul_right, hc s hs, ← sq, ← sq_abs, hc_abs, one_pow]
        have hcs' : ⟪c • u, principalNormal γ s⟫ = 1 := by
          rw [real_inner_comm]
          exact hcs
        have hnorm_diff : ‖principalNormal γ s - c • u‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, norm_principalNormal haccs,
            hcs, hcs', real_inner_self_eq_norm_sq,
            norm_smul, hu1, mul_one, Real.norm_eq_abs, ← sq_abs, hc_abs]
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))
      have hN_deriv0 : HasDerivAt (principalNormal γ) 0 t₀ :=
        (hasDerivAt_const t₀ (c • u)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds ht₀) hNu_all)
      have hN_deriv1 := hasDerivAt_principalNormal
        ((hγ.contDiffAt (hopen.mem_nhds ht₀)).of_le (by norm_num)) hreg₀ hacc₀
      have heq0 := hN_deriv1.unique hN_deriv0
      have hinnerT := congrArg (fun x : ℝ³ ↦ ⟪x, curveTangent γ t₀⟫) heq0
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_curveTangent hreg₀, inner_curveBinormal_curveTangent, mul_zero, add_zero,
        inner_zero_left, hunit t₀ ht₀, one_mul] at hinnerT
      linarith [hκ t₀ ht₀]
    have h1c2 : 0 < 1 - c ^ 2 := by linarith
    let k : ℝ := Real.sqrt (1 - c ^ 2)
    have hk_pos : 0 < k := Real.sqrt_pos.mpr h1c2
    have hB_sq : ∀ s ∈ Ioo a b,
        ⟪curveBinormal γ s, u⟫ ^ 2 = (k / Real.sqrt (1 + f s ^ 2)) ^ 2 := fun s hs ↦ by
      have h1f : 0 < 1 + f s ^ 2 := by positivity
      have hsq1 : Real.sqrt (1 + f s ^ 2) ^ 2 = 1 + f s ^ 2 := Real.sq_sqrt h1f.le
      have hsqk : k ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2.le
      rw [div_pow, hsq1, hsqk]
      have hp := hpyth s hs
      field_simp [h1f.ne']
      linarith
    have hB_cont : ContinuousOn (fun s ↦ ⟪curveBinormal γ s, u⟫) (Ioo a b) := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hBs := hasDerivAt_curveBinormal
        ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) hregs haccs
      exact (hBs.inner ℝ (hasDerivAt_const s u)).continuousAt.continuousWithinAt
    have hB_ne : ∀ s ∈ Ioo a b, ⟪curveBinormal γ s, u⟫ ≠ 0 := fun s hs h0 ↦ by
      have hsq := hB_sq s hs
      rw [h0, zero_pow two_ne_zero] at hsq
      have hpos : 0 < (k / Real.sqrt (1 + f s ^ 2)) ^ 2 := by
        have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        positivity
      linarith
    have hB_sign : (∀ s ∈ Ioo a b, ⟪curveBinormal γ s, u⟫ = k / Real.sqrt (1 + f s ^ 2)) ∨
        (∀ s ∈ Ioo a b, ⟪curveBinormal γ s, u⟫ = -(k / Real.sqrt (1 + f s ^ 2))) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hB_sq t₀ ht₀) with hpos0 | hneg0
      · left
        intro s hs
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hB_sq s hs) with hposs | hnegs
        · exact hposs
        · exfalso
          have h0_le : ⟪curveBinormal γ s, u⟫ < 0 := by
            rw [hnegs]
            have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
            linarith [div_pos hk_pos this]
          have h0_ge : 0 < ⟪curveBinormal γ t₀, u⟫ := by
            rw [hpos0]
            have : 0 < Real.sqrt (1 + f t₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
            exact div_pos hk_pos this
          have hivt := intermediate_value_uIcc (a := s) (b := t₀)
            (fun r hr ↦ (hB_cont r (mem_Ioo_of_mem_uIcc hs ht₀ hr)).mono
              (fun x hx ↦ mem_Ioo_of_mem_uIcc hs ht₀ hx))
          have hmem0 : (0 : ℝ) ∈ uIcc ⟪curveBinormal γ s, u⟫ ⟪curveBinormal γ t₀, u⟫ :=
            Set.mem_uIcc.mpr (Or.inl ⟨h0_le.le, h0_ge.le⟩)
          obtain ⟨r, hr_u, hr0⟩ := hivt hmem0
          exact hB_ne r (mem_Ioo_of_mem_uIcc hs ht₀ hr_u) hr0
      · right
        intro s hs
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hB_sq s hs) with hposs | hnegs
        · exfalso
          have h0_ge : 0 < ⟪curveBinormal γ s, u⟫ := by
            rw [hposs]
            have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
            exact div_pos hk_pos this
          have h0_lt : ⟪curveBinormal γ t₀, u⟫ < 0 := by
            rw [hneg0]
            exact neg_lt_zero.mpr (div_pos hk_pos (Real.sqrt_pos.mpr (by positivity)))
          have hivt := intermediate_value_uIcc (a := s) (b := t₀)
            (fun r hr ↦ (hB_cont r (mem_Ioo_of_mem_uIcc hs ht₀ hr)).mono
              (fun x hx ↦ mem_Ioo_of_mem_uIcc hs ht₀ hx))
          have hmem0 : (0 : ℝ) ∈ uIcc ⟪curveBinormal γ s, u⟫ ⟪curveBinormal γ t₀, u⟫ :=
            Set.mem_uIcc.mpr (Or.inr ⟨h0_lt.le, h0_ge.le⟩)
          obtain ⟨r, hr_u, hr0⟩ := hivt hmem0
          exact hB_ne r (mem_Ioo_of_mem_uIcc hs ht₀ hr_u) hr0
        · exact hnegs
    rcases hB_sign with hB_pos | hB_neg
    · refine ⟨c / k, fun s hs ↦ ?_⟩
      obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hTs := (hasDerivAt_curveTangent
        ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) hregs).inner ℝ
        (hasDerivAt_const s u)
      simp only [inner_zero_right, real_inner_smul_left, hunit s hs, one_mul, hc s hs] at hTs
      have hfs : HasDerivAt f (deriv f s) s :=
        ((hf_diff s hs).differentiableAt (hopen.mem_nhds hs)).hasDerivAt
      have hrhs := (hasDerivAt_div_sqrt_one_add_sq hfs).const_mul k
      have hev : (fun q ↦ ⟪curveTangent γ q, u⟫) =ᶠ[nhds s]
          fun q ↦ k * (f q / Real.sqrt (1 + f q ^ 2)) := by
        filter_upwards [hopen.mem_nhds hs] with q hq
        rw [hrel q hq, hB_pos q hq]
        ring
      have heq_deriv := hTs.unique (hrhs.congr_of_eventuallyEq hev)
      rw [normalIndicatrixGeodesicCurvature_eq_deriv_div (hκ s hs)]
      change deriv f s / (frenetCurvature γ s *
        ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) = c / k
      have hden : frenetCurvature γ s * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)) ≠ 0 := by
        have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have := hκ s hs
        positivity
      have hden1 : (1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2) ≠ 0 := by
        have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        positivity
      field_simp [hden1] at heq_deriv
      rw [div_eq_div_iff hden hk_pos.ne']
      linear_combination -heq_deriv
    · refine ⟨-(c / k), fun s hs ↦ ?_⟩
      obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hTs := (hasDerivAt_curveTangent
        ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) hregs).inner ℝ
        (hasDerivAt_const s u)
      simp only [inner_zero_right, real_inner_smul_left, hunit s hs, one_mul, hc s hs] at hTs
      have hfs : HasDerivAt f (deriv f s) s :=
        ((hf_diff s hs).differentiableAt (hopen.mem_nhds hs)).hasDerivAt
      have hrhs := ((hasDerivAt_div_sqrt_one_add_sq hfs).const_mul k).neg
      have hev : (fun q ↦ ⟪curveTangent γ q, u⟫) =ᶠ[nhds s]
          fun q ↦ -(k * (f q / Real.sqrt (1 + f q ^ 2))) := by
        filter_upwards [hopen.mem_nhds hs] with q hq
        rw [hrel q hq, hB_neg q hq]
        ring
      have heq_deriv := hTs.unique (hrhs.congr_of_eventuallyEq hev)
      rw [normalIndicatrixGeodesicCurvature_eq_deriv_div (hκ s hs)]
      change deriv f s / (frenetCurvature γ s *
        ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) = -(c / k)
      have hden : frenetCurvature γ s * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)) ≠ 0 := by
        have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have := hκ s hs
        positivity
      have hden1 : (1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2) ≠ 0 := by
        have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
        positivity
      field_simp [hden1] at heq_deriv
      rw [neg_div', div_eq_div_iff hden hk_pos.ne']
      linear_combination heq_deriv
  · let r : ℝ := Real.sqrt (1 + m ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
    let cθ : ℝ := m / r
    let sθ : ℝ := 1 / r
    have hcs_sq : cθ ^ 2 + sθ ^ 2 = 1 := by
      dsimp [cθ, sθ]
      field_simp [hr_pos.ne']
      linarith
    let U : ℝ → ℝ³ := fun s ↦
      (sθ * f s / Real.sqrt (1 + f s ^ 2)) • curveTangent γ s +
        cθ • principalNormal γ s +
        (sθ / Real.sqrt (1 + f s ^ 2)) • curveBinormal γ s
    have hU_has : ∀ s ∈ Ioo a b, HasDerivAt U 0 s := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
      have hfs : HasDerivAt f (deriv f s) s :=
        ((hf_diff s hs).differentiableAt (hopen.mem_nhds hs)).hasDerivAt
      have hσs : deriv f s = m * (frenetCurvature γ s *
          ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) := by
        have h1 := hm s hs
        rw [normalIndicatrixGeodesicCurvature_eq_deriv_div (hκ s hs)] at h1
        change deriv f s / (frenetCurvature γ s *
          ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) = m at h1
        have hden : frenetCurvature γ s * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)) ≠ 0 := by
          have : 0 < Real.sqrt (1 + f s ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have := hκ s hs
          positivity
        exact (div_eq_iff hden).mp h1
      have hc1 : HasDerivAt (fun q ↦ sθ * f q / Real.sqrt (1 + f q ^ 2))
          (sθ * (deriv f s / ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)))) s := by
        simpa [mul_div_assoc] using (hasDerivAt_div_sqrt_one_add_sq hfs).const_mul sθ
      have hc3 : HasDerivAt (fun q ↦ sθ / Real.sqrt (1 + f q ^ 2))
          (sθ * (-(f s * deriv f s) / ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)))) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv_sqrt_one_add_sq hfs).const_mul sθ
      have hTs := hasDerivAt_curveTangent (hγs.of_le (by norm_num)) hregs
      have hNs := hasDerivAt_principalNormal (hγs.of_le (by norm_num)) hregs haccs
      have hBs := hasDerivAt_curveBinormal (hγs.of_le (by norm_num)) hregs haccs
      rw [hunit s hs, one_mul] at hTs hNs hBs
      refine ((hc1.smul hTs).add (hNs.const_smul cθ) |>.add (hc3.smul hBs)).congr_deriv ?_
      have hrt : Real.sqrt (1 + f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have hden : (1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2) ≠ 0 := by positivity
      have hτ : frenetTorsion γ s = f s * frenetCurvature γ s := by
        dsimp [f]; field_simp [(hκ s hs).ne']
      rw [hσs, hτ]
      have hcoeffT :
          sθ * ((m * (frenetCurvature γ s * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)))) /
              ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) +
            cθ * -frenetCurvature γ s = 0 := by
        dsimp [sθ, cθ]
        field_simp [hden, hr_pos.ne']
        ring
      have hcoeffN :
          (sθ * f s / Real.sqrt (1 + f s ^ 2)) * frenetCurvature γ s +
            (sθ / Real.sqrt (1 + f s ^ 2)) * -(f s * frenetCurvature γ s) = 0 := by
        ring
      have hcoeffB :
          cθ * (f s * frenetCurvature γ s) +
            sθ * (-(f s * (m * (frenetCurvature γ s *
              ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))))) /
              ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) = 0 := by
        dsimp [sθ, cθ]
        field_simp [hden, hr_pos.ne']
        ring
      calc _ = (sθ * ((m * (frenetCurvature γ s * ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)))) /
              ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))) +
            cθ * -frenetCurvature γ s) • curveTangent γ s +
          ((sθ * f s / Real.sqrt (1 + f s ^ 2)) * frenetCurvature γ s +
            (sθ / Real.sqrt (1 + f s ^ 2)) * -(f s * frenetCurvature γ s)) •
              principalNormal γ s +
          (cθ * (f s * frenetCurvature γ s) +
            sθ * (-(f s * (m * (frenetCurvature γ s *
              ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2))))) /
              ((1 + f s ^ 2) * Real.sqrt (1 + f s ^ 2)))) • curveBinormal γ s := by
            module
        _ = 0 := by rw [hcoeffT, hcoeffN, hcoeffB, zero_smul, zero_smul, zero_smul, add_zero,
            add_zero]
    have hU_const : ∀ s ∈ Ioo a b, U s = U t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_Ioo hU_has hs ht₀
    obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
    have hU_norm : ‖U t₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq]
      simp only [U, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_curveTangent_principalNormal, inner_principalNormal_curveTangent,
        inner_curveTangent_curveBinormal, inner_curveBinormal_curveTangent,
        inner_principalNormal_curveBinormal, inner_curveBinormal_principalNormal,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_pow,
        norm_curveTangent hreg₀, norm_principalNormal hacc₀, norm_curveBinormal hreg₀ hacc₀]
      have h1f : 0 < 1 + f t₀ ^ 2 := by positivity
      have hsq : Real.sqrt (1 + f t₀ ^ 2) ^ 2 = 1 + f t₀ ^ 2 := Real.sq_sqrt h1f.le
      have hsum :
          (sθ * f t₀ / Real.sqrt (1 + f t₀ ^ 2)) ^ 2 * 1 +
            cθ ^ 2 * 1 +
            (sθ / Real.sqrt (1 + f t₀ ^ 2)) ^ 2 * 1 =
            cθ ^ 2 + sθ ^ 2 := by
        field_simp [h1f.ne']
        rw [hsq]
        ring
      linarith [hsum, hcs_sq]
    refine ⟨U t₀, hU_norm, cθ, fun s hs ↦ ?_⟩
    obtain ⟨_, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    rw [← hU_const s hs]
    simp only [U, inner_add_right, real_inner_smul_right, inner_principalNormal_curveTangent,
      inner_principalNormal_curveBinormal, real_inner_self_eq_norm_sq,
      norm_principalNormal haccs]
    ring

/-! ### Rectifying Curves and Chen's Characterization -/

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ lies in its rectifying plane at every
parameter $s \in I$ if $\langle \gamma(s), N_\gamma(s) \rangle = 0$ for all $s \in I$. -/
def IsRectifyingPlaneCurveOn (γ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ⟪γ s, principalNormal γ s⟫ = 0

/-- Definitional unfolding of `IsRectifyingPlaneCurveOn`. -/
lemma isRectifyingPlaneCurveOn_def (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsRectifyingPlaneCurveOn γ I = (∀ s ∈ I, ⟪γ s, principalNormal γ s⟫ = 0) := by
  rfl

/-- Logical characterization of `IsRectifyingPlaneCurveOn`. -/
@[simp, grind =]
lemma isRectifyingPlaneCurveOn_iff {γ : ℝ → ℝ³} {I : Set ℝ} :
    IsRectifyingPlaneCurveOn γ I ↔ ∀ s ∈ I, ⟪γ s, principalNormal γ s⟫ = 0 := by
  rfl

/-- At points where $\kappa_\gamma(s) > 0$, $\gamma(s)$ lies in its rectifying plane if and only
if $\gamma(s) = \lambda(s) T_\gamma(s) + \mu(s) B_\gamma(s)$ for some
$\lambda(s), \mu(s) \in \mathbb{R}$. -/
theorem isRectifyingPlaneCurveOn_iff_exists_linear_comb {γ : ℝ → ℝ³} {I : Set ℝ}
    (hκ : ∀ s ∈ I, 0 < frenetCurvature γ s) :
    IsRectifyingPlaneCurveOn γ I ↔
      ∀ s ∈ I, ∃ lam mu : ℝ, γ s = lam • curveTangent γ s + mu • curveBinormal γ s := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    refine ⟨⟪curveTangent γ s, γ s⟫, ⟪curveBinormal γ s, γ s⟫, ?_⟩
    have hexp := (isRightHandedFrame3_frenetFrame hreg hacc).eq_inner_smul_add (γ s)
    have h0 : ⟪principalNormal γ s, γ s⟫ = 0 := by
      rw [real_inner_comm]
      exact h s hs
    rw [h0, zero_smul, add_zero] at hexp
    exact hexp
  · rcases h s hs with ⟨lam, mu, heq⟩
    rw [heq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal, mul_zero,
      mul_zero, add_zero]

/-- A space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ is *congruent to a rectifying curve* on
$I \subseteq \mathbb{R}$ if there exist a proper orthogonal linear isometry
$\rho : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$ ($\det \rho = 1$) and a translation
vector $c \in \mathbb{R}^3$ such that $s \mapsto \rho(\gamma(s)) + c$ is a rectifying plane curve
on $I$. -/
def IsCongruentToRectifyingCurveOn (γ : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ∃ (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
    ρ.toLinearMap.det = 1 ∧ IsRectifyingPlaneCurveOn (fun s ↦ ρ (γ s) + c) I

/-- Definitional unfolding of `IsCongruentToRectifyingCurveOn`. -/
lemma isCongruentToRectifyingCurveOn_def (γ : ℝ → ℝ³) (I : Set ℝ) :
    IsCongruentToRectifyingCurveOn γ I =
      (∃ (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
        ρ.toLinearMap.det = 1 ∧ IsRectifyingPlaneCurveOn (fun s ↦ ρ (γ s) + c) I) := by
  rfl

/-- Logical characterization of `IsCongruentToRectifyingCurveOn`. -/
@[simp, grind =]
lemma isCongruentToRectifyingCurveOn_iff {γ : ℝ → ℝ³} {I : Set ℝ} :
    IsCongruentToRectifyingCurveOn γ I ↔
      ∃ (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³),
        ρ.toLinearMap.det = 1 ∧ IsRectifyingPlaneCurveOn (fun s ↦ ρ (γ s) + c) I := by
  rfl

/-- Every rectifying plane curve is congruent to a rectifying curve (via the identity motion). -/
theorem IsRectifyingPlaneCurveOn.isCongruentToRectifyingCurveOn {γ : ℝ → ℝ³} {I : Set ℝ}
    (h : IsRectifyingPlaneCurveOn γ I) : IsCongruentToRectifyingCurveOn γ I := by
  refine ⟨LinearIsometryEquiv.refl ℝ ℝ³, 0, ?_, ?_⟩
  · simp
  · simpa [isRectifyingPlaneCurveOn_iff] using h

/-- **Chen's characterization of rectifying curves**: for a $C^3$ unit-speed space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on a nonempty open interval $(a, b)$ ($a < b$) with
$\kappa_\gamma(s) > 0$ for all $s \in (a, b)$, $\gamma$ is congruent to a rectifying curve on
$(a, b)$ if and only if there exist constants $c_1, c_2 \in \mathbb{R}$ with $c_1 \neq 0$ such
that $\tau_\gamma(s) / \kappa_\gamma(s) = c_1 s + c_2$ for all $s \in (a, b)$. -/
theorem isCongruentToRectifyingCurveOn_Ioo_iff_torsion_div_curvature_affine
    {γ : ℝ → ℝ³} {a b : ℝ} (hab : a < b) (hγ : ContDiffOn ℝ 3 γ (Ioo a b))
    (hunit : ∀ s ∈ Ioo a b, ‖deriv γ s‖ = 1)
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature γ s) :
    IsCongruentToRectifyingCurveOn γ (Ioo a b) ↔
      ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧
        ∀ s ∈ Ioo a b, frenetTorsion γ s / frenetCurvature γ s = c₁ * s + c₂ := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  refine ⟨fun ⟨ρ, c, hdet, hrect⟩ ↦ ?_, fun ⟨c₁, c₂, hc₁, haff⟩ ↦ ?_⟩
  · let α : ℝ → ℝ³ := fun s ↦ ρ (γ s) + c
    have hα : ContDiffOn ℝ 3 α (Ioo a b) :=
      ((ρ.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 3)).comp_contDiffOn hγ).add
        contDiffOn_const
    have hα_unit : ∀ s ∈ Ioo a b, ‖deriv α s‖ = 1 := fun s hs ↦ by
      have hd := ((hγ.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hdα : deriv α s = ρ (deriv γ s) :=
        ((ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd).add_const c).deriv
      rw [hdα, ρ.norm_map, hunit s hs]
    have hα_κ : ∀ s ∈ Ioo a b, frenetCurvature α s = frenetCurvature γ s := fun s hs ↦
      frenetCurvature_rigidMotion ρ.toLinearIsometry c
        ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num))
    have hα_τ : ∀ s ∈ Ioo a b, frenetTorsion α s = frenetTorsion γ s := fun s hs ↦ by
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      exact frenetTorsion_rigidMotion_of_det_one hdet c
        (hγ.contDiffAt (hopen.mem_nhds hs)) hreg hacc
    have hT_has : ∀ s ∈ Ioo a b, HasDerivAt (fun q ↦ ⟪α q, curveTangent α q⟫ - q) 0 s :=
      fun s hs ↦ by
        have hκs : 0 < frenetCurvature α s := (hα_κ s hs).symm ▸ hκ s hs
        obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp hκs
        have hαs := ((hα.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
        have hTs := hasDerivAt_curveTangent
          ((hα.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num)) hregs
        rw [hα_unit s hs, one_mul] at hTs
        have hd_eq : deriv α s = curveTangent α s := by
          rw [curveTangent_def, hα_unit s hs, inv_one, one_smul]
        refine ((hαs.inner ℝ hTs).sub (hasDerivAt_id s)).congr_deriv ?_
        rw [hd_eq, real_inner_self_eq_norm_sq, norm_curveTangent hregs, one_pow,
          real_inner_smul_right, hrect s hs, mul_zero]
        ring
    let d₀ : ℝ := ⟪α t₀, curveTangent α t₀⟫ - t₀
    have hT_eq : ∀ s ∈ Ioo a b, ⟪α s, curveTangent α s⟫ = s + d₀ := fun s hs ↦ by
      have h0 := eq_of_hasDerivAt_zero_Ioo hT_has hs ht₀
      linarith
    have hB_has : ∀ s ∈ Ioo a b, HasDerivAt (fun q ↦ ⟪α q, curveBinormal α q⟫) 0 s :=
      fun s hs ↦ by
        have hκs : 0 < frenetCurvature α s := (hα_κ s hs).symm ▸ hκ s hs
        obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp hκs
        have hαs := ((hα.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
        have hBs := hasDerivAt_curveBinormal (hα.contDiffAt (hopen.mem_nhds hs)) hregs haccs
        rw [hα_unit s hs, one_mul] at hBs
        have hd_eq : deriv α s = curveTangent α s := by
          rw [curveTangent_def, hα_unit s hs, inv_one, one_smul]
        refine (hαs.inner ℝ hBs).congr_deriv ?_
        rw [hd_eq, inner_curveTangent_curveBinormal, real_inner_smul_right, hrect s hs, mul_zero]
        ring
    let d₁ : ℝ := ⟪α t₀, curveBinormal α t₀⟫
    have hB_eq : ∀ s ∈ Ioo a b, ⟪α s, curveBinormal α s⟫ = d₁ := fun s hs ↦
      eq_of_hasDerivAt_zero_Ioo hB_has hs ht₀
    have hN_rel : ∀ s ∈ Ioo a b,
        frenetCurvature α s * (s + d₀) = frenetTorsion α s * d₁ := fun s hs ↦ by
      have hκs : 0 < frenetCurvature α s := (hα_κ s hs).symm ▸ hκ s hs
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp hκs
      have hαs := ((hα.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hNs := hasDerivAt_principalNormal (hα.contDiffAt (hopen.mem_nhds hs)) hregs haccs
      rw [hα_unit s hs, one_mul, one_mul] at hNs
      have hd_eq : deriv α s = curveTangent α s := by
        rw [curveTangent_def, hα_unit s hs, inv_one, one_smul]
      have hin := hαs.inner ℝ hNs
      have h0 := hin.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hrect))
      rw [hd_eq, inner_curveTangent_principalNormal, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, hT_eq s hs, hB_eq s hs] at h0
      linarith
    have hd₁_ne : d₁ ≠ 0 := fun hd₁0 ↦ by
      have h0 := hN_rel t₀ ht₀
      rw [hd₁0, mul_zero] at h0
      have hκ₀ : frenetCurvature α t₀ ≠ 0 := ((hα_κ t₀ ht₀).symm ▸ hκ t₀ ht₀).ne'
      have ht₀_eq : t₀ + d₀ = 0 := (mul_eq_zero.mp h0).resolve_left hκ₀
      let t₁ : ℝ := (t₀ + b) / 2
      have ht₁ : t₁ ∈ Ioo a b := ⟨by dsimp [t₁, t₀]; linarith, by dsimp [t₁, t₀]; linarith⟩
      have h1 := hN_rel t₁ ht₁
      rw [hd₁0, mul_zero] at h1
      have hκ₁ : frenetCurvature α t₁ ≠ 0 := ((hα_κ t₁ ht₁).symm ▸ hκ t₁ ht₁).ne'
      have ht₁_eq : t₁ + d₀ = 0 := (mul_eq_zero.mp h1).resolve_left hκ₁
      dsimp [t₁, t₀] at ht₀_eq ht₁_eq
      linarith
    refine ⟨1 / d₁, d₀ / d₁, one_div_ne_zero hd₁_ne, fun s hs ↦ ?_⟩
    rw [← hα_κ s hs, ← hα_τ s hs]
    have hκs : frenetCurvature α s ≠ 0 := ((hα_κ s hs).symm ▸ hκ s hs).ne'
    have hr := hN_rel s hs
    field_simp [hκs, hd₁_ne]
    linarith
  · let P : ℝ → ℝ³ := fun s ↦
      γ s - (s + c₂ / c₁) • curveTangent γ s - (1 / c₁) • curveBinormal γ s
    have hP_has : ∀ s ∈ Ioo a b, HasDerivAt P 0 s := fun s hs ↦ by
      obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
      have hd_γ := (hγs.differentiableAt (by norm_num)).hasDerivAt
      have hd_eq : deriv γ s = curveTangent γ s := by
        rw [curveTangent_def, hunit s hs, inv_one, one_smul]
      have hTs := hasDerivAt_curveTangent (hγs.of_le (by norm_num)) hregs
      have hBs := hasDerivAt_curveBinormal hγs hregs haccs
      rw [hunit s hs, one_mul] at hTs hBs
      have hlin : HasDerivAt (fun q ↦ q + c₂ / c₁) 1 s :=
        (hasDerivAt_id s).add_const (c₂ / c₁)
      have hterm1 := hlin.smul hTs
      have hterm2 := hBs.const_smul (1 / c₁)
      have hτ : frenetTorsion γ s = (c₁ * s + c₂) * frenetCurvature γ s :=
        (div_eq_iff (hκ s hs).ne').mp (haff s hs)
      refine ((hd_γ.sub hterm1).sub hterm2).congr_deriv ?_
      rw [hd_eq, one_smul, hτ]
      have hcoeffN :
          -((s + c₂ / c₁) * frenetCurvature γ s) -
            (1 / c₁) * -((c₁ * s + c₂) * frenetCurvature γ s) = 0 := by
        field_simp [hc₁]
        ring
      have hvec :
          curveTangent γ s -
              ((s + c₂ / c₁) • (frenetCurvature γ s • principalNormal γ s) + curveTangent γ s) -
              (1 / c₁) • (-((c₁ * s + c₂) * frenetCurvature γ s) • principalNormal γ s)
            = (-((s + c₂ / c₁) * frenetCurvature γ s) -
                (1 / c₁) * -((c₁ * s + c₂) * frenetCurvature γ s)) • principalNormal γ s := by
        module
      rw [hvec, hcoeffN, zero_smul]
    have hP_const : ∀ s ∈ Ioo a b, P s = P t₀ := fun s hs ↦
      eq_of_hasDerivAt_zero_Ioo hP_has hs ht₀
    refine ⟨LinearIsometryEquiv.refl ℝ ℝ³, -P t₀, by simp, fun s hs ↦ ?_⟩
    have hdiff : γ s + -P t₀ = (s + c₂ / c₁) • curveTangent γ s + (1 / c₁) • curveBinormal γ s := by
      have hp : P s = P t₀ := hP_const s hs
      have hPs : P s = γ s - (s + c₂ / c₁) • curveTangent γ s - (1 / c₁) • curveBinormal γ s :=
        rfl
      rw [← hp, hPs]
      abel
    have hN : principalNormal (fun q ↦ (LinearIsometryEquiv.refl ℝ ℝ³) (γ q) + -P t₀) s =
        principalNormal γ s :=
      principalNormal_rigidMotion (LinearIsometryEquiv.refl ℝ ℝ³).toLinearIsometry (-P t₀)
        ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num))
    simp only [LinearIsometryEquiv.coe_refl, id_eq] at hN ⊢
    rw [hN, hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_curveTangent_principalNormal, inner_curveBinormal_principalNormal,
      mul_zero, mul_zero, add_zero]

end Papers.arxiv_1602_03413
