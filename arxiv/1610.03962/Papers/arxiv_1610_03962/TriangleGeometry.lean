module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Hofbauer, "A simple proof of
   Feuerbach's theorem", arXiv:1610.03962 (v1), https://arxiv.org/abs/1610.03962v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Circumcenter Vector Identities, Heron's Formula, and Classical Triangle Radii

This module formalizes the foundational metric and inner-product identities for a nondegenerate
Euclidean triangle $\triangle ABC$ in an affine inner-product torsor $(V, P)$ used in Franz
Hofbauer's vector proof of Feuerbach's theorem (`arXiv:1610.03962v1`).

## Main declarations

* `Papers.arxiv_1610_03962.sideA`, `sideB`, `sideC`, `semiperimeter`: side lengths
  $a = \lvert BC \rvert$, $b = \lvert AC \rvert$, $c = \lvert AB \rvert$ and semiperimeter
  $s = \frac{1}{2}(a + b + c)$ of an `Affine.Triangle ℝ P`.
* `Papers.arxiv_1610_03962.vecA`, `vecB`, `vecC`: displacement vectors
  $\mathbf{u} = A -_{\mathrm{v}} O$, $\mathbf{v} = B -_{\mathrm{v}} O$,
  $\mathbf{w} = C -_{\mathrm{v}} O$ from the circumcenter $O$.
* `Papers.arxiv_1610_03962.norm_linear_comb_sq`: Hofbauer's distance lemma
  $\lVert d_a \mathbf{u} + d_b \mathbf{v} + d_c \mathbf{w} \rVert^2
  = R^2 (d_a + d_b + d_c)^2 - (a^2 d_b d_c + b^2 d_a d_c + c^2 d_a d_b)$.
* `Papers.arxiv_1610_03962.sixteen_mul_volume_sq`, `heron_volume_sq`: expanded and factored forms
  of Heron's area formula for $\Delta = t.\mathrm{volume}$.
* `Papers.arxiv_1610_03962.inradius_eq_volume_div_semiperimeter`,
  `exradius_singleton_two_eq`, `circumradius_eq_mul_sides_div_four_volume`,
  `inradius_mul_circumradius`, `exradius_singleton_two_mul_circumradius`: classical formulas
  $r = \Delta / s$, $r_c = \Delta / (s - c)$, $R = abc / (4\Delta)$, $rR = abc / (4s)$, and
  $r_c R = abc / (4(s - c))$.

## Source correspondence

* Setup (`main.tex`, lines 88–93):
  `sideA`, `sideB`, `sideC`, `semiperimeter`, `vecA`, `vecB`, `vecC`, `norm_vecA`, `norm_vecB`,
  `norm_vecC`, `norm_vecB_sub_vecC`, `norm_vecA_sub_vecC`, `norm_vecA_sub_vecB`.
* Unnumbered Lemma (`main.tex`, lines 119–135):
  `inner_vecA_vecB`, `inner_vecA_vecC`, `inner_vecB_vecC`, `norm_linear_comb_sq`.
* Area and radius identities (`main.tex`, lines 137–141):
  `sixteen_mul_volume_sq`, `heron_volume_sq`, `inradius_eq_volume_div_semiperimeter`,
  `exradius_singleton_two_eq`, `circumradius_eq_mul_sides_div_four_volume`,
  `inradius_mul_circumradius`, `exradius_singleton_two_mul_circumradius`.
-/

@[expose] public section

open Affine EuclideanGeometry
open scoped RealInnerProductSpace

namespace Papers.arxiv_1610_03962

section SideLengths

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Side length $a = \lvert BC \rvert$ opposite vertex $A = t.\mathrm{points}\,0$. -/
noncomputable def sideA (t : Triangle ℝ P) : ℝ :=
  dist (t.points 1) (t.points 2)

/-- Side length $b = \lvert AC \rvert$ opposite vertex $B = t.\mathrm{points}\,1$. -/
noncomputable def sideB (t : Triangle ℝ P) : ℝ :=
  dist (t.points 0) (t.points 2)

/-- Side length $c = \lvert AB \rvert$ opposite vertex $C = t.\mathrm{points}\,2$. -/
noncomputable def sideC (t : Triangle ℝ P) : ℝ :=
  dist (t.points 0) (t.points 1)

/-- Semiperimeter $s = \frac{1}{2}(a + b + c)$ of triangle $t$. -/
noncomputable def semiperimeter (t : Triangle ℝ P) : ℝ :=
  2⁻¹ * (sideA t + sideB t + sideC t)

/-- Definitional unfolding of `sideA`. -/
theorem sideA_def (t : Triangle ℝ P) : sideA t = dist (t.points 1) (t.points 2) := rfl

/-- Definitional unfolding of `sideB`. -/
theorem sideB_def (t : Triangle ℝ P) : sideB t = dist (t.points 0) (t.points 2) := rfl

/-- Definitional unfolding of `sideC`. -/
theorem sideC_def (t : Triangle ℝ P) : sideC t = dist (t.points 0) (t.points 1) := rfl

/-- Definitional unfolding of `semiperimeter`. -/
theorem semiperimeter_def (t : Triangle ℝ P) :
    semiperimeter t = 2⁻¹ * (sideA t + sideB t + sideC t) := rfl

/-- Side length $a$ is strictly positive for an affine-independent triangle. -/
theorem sideA_pos (t : Triangle ℝ P) : 0 < sideA t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- Side length $b$ is strictly positive for an affine-independent triangle. -/
theorem sideB_pos (t : Triangle ℝ P) : 0 < sideB t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- Side length $c$ is strictly positive for an affine-independent triangle. -/
theorem sideC_pos (t : Triangle ℝ P) : 0 < sideC t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- The semiperimeter $s$ is strictly positive. -/
theorem semiperimeter_pos (t : Triangle ℝ P) : 0 < semiperimeter t := by
  rw [semiperimeter_def]
  have ha := sideA_pos t
  have hb := sideB_pos t
  have hc := sideC_pos t
  linarith

/-- Strict triangle inequality $a < b + c$ for nondegenerate triangles. -/
theorem sideA_lt_sideB_add_sideC (t : Triangle ℝ P) : sideA t < sideB t + sideC t := by
  rw [sideA_def, sideB_def, sideC_def]
  have hnc : ¬Collinear ℝ ({t.points 1, t.points 0, t.points 2} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide) (by decide) (by decide)).1 t.independent
  have hlt := dist_lt_dist_add_dist_iff
    (a := t.points 1) (b := t.points 0) (c := t.points 2) |>.2 (fun hw ↦ hnc hw.collinear)
  linarith [dist_comm (t.points 1) (t.points 0)]

/-- Strict triangle inequality $b < a + c$ for nondegenerate triangles. -/
theorem sideB_lt_sideA_add_sideC (t : Triangle ℝ P) : sideB t < sideA t + sideC t := by
  rw [sideA_def, sideB_def, sideC_def]
  have hnc : ¬Collinear ℝ ({t.points 0, t.points 1, t.points 2} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide) (by decide) (by decide)).1 t.independent
  have hlt := dist_lt_dist_add_dist_iff
    (a := t.points 0) (b := t.points 1) (c := t.points 2) |>.2 (fun hw ↦ hnc hw.collinear)
  linarith [dist_comm (t.points 1) (t.points 2)]

/-- Strict triangle inequality $c < a + b$ for nondegenerate triangles. -/
theorem sideC_lt_sideA_add_sideB (t : Triangle ℝ P) : sideC t < sideA t + sideB t := by
  rw [sideA_def, sideB_def, sideC_def]
  have hnc : ¬Collinear ℝ ({t.points 0, t.points 2, t.points 1} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide) (by decide) (by decide)).1 t.independent
  have hlt := dist_lt_dist_add_dist_iff
    (a := t.points 0) (b := t.points 2) (c := t.points 1) |>.2 (fun hw ↦ hnc hw.collinear)
  linarith [dist_comm (t.points 2) (t.points 1)]

/-- Excess $s - a > 0$ for nondegenerate triangles. -/
theorem semiperimeter_sub_sideA_pos (t : Triangle ℝ P) : 0 < semiperimeter t - sideA t := by
  rw [semiperimeter_def]
  linarith [sideA_lt_sideB_add_sideC t]

/-- Excess $s - b > 0$ for nondegenerate triangles. -/
theorem semiperimeter_sub_sideB_pos (t : Triangle ℝ P) : 0 < semiperimeter t - sideB t := by
  rw [semiperimeter_def]
  linarith [sideB_lt_sideA_add_sideC t]

/-- Excess $s - c > 0$ for nondegenerate triangles. -/
theorem semiperimeter_sub_sideC_pos (t : Triangle ℝ P) : 0 < semiperimeter t - sideC t := by
  rw [semiperimeter_def]
  linarith [sideC_lt_sideA_add_sideB t]

end SideLengths

section CircumcenterVectors

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Displacement vector $\mathbf{u} = A -_{\mathrm{v}} O$ from circumcenter $O$ to vertex $A$. -/
noncomputable def vecA (t : Triangle ℝ P) : V :=
  t.points 0 -ᵥ t.circumcenter

/-- Displacement vector $\mathbf{v} = B -_{\mathrm{v}} O$ from circumcenter $O$ to vertex $B$. -/
noncomputable def vecB (t : Triangle ℝ P) : V :=
  t.points 1 -ᵥ t.circumcenter

/-- Displacement vector $\mathbf{w} = C -_{\mathrm{v}} O$ from circumcenter $O$ to vertex $C$. -/
noncomputable def vecC (t : Triangle ℝ P) : V :=
  t.points 2 -ᵥ t.circumcenter

/-- Definitional unfolding of `vecA`. -/
theorem vecA_def (t : Triangle ℝ P) : vecA t = t.points 0 -ᵥ t.circumcenter := rfl

/-- Definitional unfolding of `vecB`. -/
theorem vecB_def (t : Triangle ℝ P) : vecB t = t.points 1 -ᵥ t.circumcenter := rfl

/-- Definitional unfolding of `vecC`. -/
theorem vecC_def (t : Triangle ℝ P) : vecC t = t.points 2 -ᵥ t.circumcenter := rfl

/-- Norm identity $\lVert \mathbf{u} \rVert = R$. -/
@[simp]
theorem norm_vecA (t : Triangle ℝ P) : ‖vecA t‖ = t.circumradius := by
  rw [vecA_def, ← dist_eq_norm_vsub]
  exact t.dist_circumcenter_eq_circumradius 0

/-- Norm identity $\lVert \mathbf{v} \rVert = R$. -/
@[simp]
theorem norm_vecB (t : Triangle ℝ P) : ‖vecB t‖ = t.circumradius := by
  rw [vecB_def, ← dist_eq_norm_vsub]
  exact t.dist_circumcenter_eq_circumradius 1

/-- Norm identity $\lVert \mathbf{w} \rVert = R$. -/
@[simp]
theorem norm_vecC (t : Triangle ℝ P) : ‖vecC t‖ = t.circumradius := by
  rw [vecC_def, ← dist_eq_norm_vsub]
  exact t.dist_circumcenter_eq_circumradius 2

/-- Norm of difference $\lVert \mathbf{v} - \mathbf{w} \rVert = a$. -/
@[simp]
theorem norm_vecB_sub_vecC (t : Triangle ℝ P) : ‖vecB t - vecC t‖ = sideA t := by
  rw [vecB_def, vecC_def, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, sideA_def]

/-- Norm of difference $\lVert \mathbf{u} - \mathbf{w} \rVert = b$. -/
@[simp]
theorem norm_vecA_sub_vecC (t : Triangle ℝ P) : ‖vecA t - vecC t‖ = sideB t := by
  rw [vecA_def, vecC_def, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, sideB_def]

/-- Norm of difference $\lVert \mathbf{u} - \mathbf{v} \rVert = c$. -/
@[simp]
theorem norm_vecA_sub_vecB (t : Triangle ℝ P) : ‖vecA t - vecB t‖ = sideC t := by
  rw [vecA_def, vecB_def, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, sideC_def]

/-- Inner product identity $\langle \mathbf{u}, \mathbf{v} \rangle = R^2 - \frac{1}{2} c^2$. -/
theorem inner_vecA_vecB (t : Triangle ℝ P) :
    ⟪vecA t, vecB t⟫ = t.circumradius ^ 2 - 2⁻¹ * sideC t ^ 2 := by
  rw [vecA_def, vecB_def, t.inner_vsub_circumcenter_vsub_circumcenter 0 1, sideC_def]
  ring

/-- Inner product identity $\langle \mathbf{u}, \mathbf{w} \rangle = R^2 - \frac{1}{2} b^2$. -/
theorem inner_vecA_vecC (t : Triangle ℝ P) :
    ⟪vecA t, vecC t⟫ = t.circumradius ^ 2 - 2⁻¹ * sideB t ^ 2 := by
  rw [vecA_def, vecC_def, t.inner_vsub_circumcenter_vsub_circumcenter 0 2, sideB_def]
  ring

/-- Inner product identity $\langle \mathbf{v}, \mathbf{w} \rangle = R^2 - \frac{1}{2} a^2$. -/
theorem inner_vecB_vecC (t : Triangle ℝ P) :
    ⟪vecB t, vecC t⟫ = t.circumradius ^ 2 - 2⁻¹ * sideA t ^ 2 := by
  rw [vecB_def, vecC_def, t.inner_vsub_circumcenter_vsub_circumcenter 1 2, sideA_def]
  ring

/-- Hofbauer's distance lemma: for any $d_a, d_b, d_c \in \mathbb{R}$,
$\lVert d_a \mathbf{u} + d_b \mathbf{v} + d_c \mathbf{w} \rVert^2
= R^2 (d_a + d_b + d_c)^2 - (a^2 d_b d_c + b^2 d_a d_c + c^2 d_a d_b)$. -/
theorem norm_linear_comb_sq (t : Triangle ℝ P) (da db dc : ℝ) :
    ‖da • vecA t + db • vecB t + dc • vecC t‖ ^ 2 =
      t.circumradius ^ 2 * (da + db + dc) ^ 2 -
        (sideA t ^ 2 * db * dc + sideB t ^ 2 * da * dc + sideC t ^ 2 * da * db) := by
  have hba : ⟪vecB t, vecA t⟫ = ⟪vecA t, vecB t⟫ := real_inner_comm _ _
  have hca : ⟪vecC t, vecA t⟫ = ⟪vecA t, vecC t⟫ := real_inner_comm _ _
  have hcb : ⟪vecC t, vecB t⟫ = ⟪vecB t, vecC t⟫ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hba, hca, hcb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, norm_vecA, norm_vecB, norm_vecC, inner_vecA_vecB, inner_vecA_vecC,
    inner_vecB_vecC]
  ring

end CircumcenterVectors

section HeronAndRadii

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Expanded Heron's formula $16 \Delta^2 = 2a^2b^2 + 2a^2c^2 + 2b^2c^2 - a^4 - b^4 - c^4$. -/
theorem sixteen_mul_volume_sq (t : Triangle ℝ P) :
    16 * t.volume ^ 2 =
      2 * sideA t ^ 2 * sideB t ^ 2 + 2 * sideA t ^ 2 * sideC t ^ 2 +
        2 * sideB t ^ 2 * sideC t ^ 2 - sideA t ^ 4 - sideB t ^ 4 - sideC t ^ 4 := by
  have hvol :=
    t.volume_eq_mul_sin (i₁ := 0) (i₂ := 2) (i₃ := 1) (by decide) (by decide) (by decide)
  have hcos := EuclideanGeometry.law_cos (t.points 0) (t.points 2) (t.points 1)
  have hsc := Real.sin_sq_add_cos_sq (∠ (t.points 0) (t.points 2) (t.points 1))
  rw [dist_comm (t.points 2) (t.points 1)] at hvol
  rw [← sideB_def, ← sideA_def] at hvol hcos
  rw [← sideC_def] at hcos
  have hsin_sq :
      (sideA t * sideB t * Real.sin (∠ (t.points 0) (t.points 2) (t.points 1))) ^ 2 =
        4 * t.volume ^ 2 := by
    rw [hvol]
    ring
  have hcos_eq :
      2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) =
        sideA t ^ 2 + sideB t ^ 2 - sideC t ^ 2 := by
    linarith
  calc
    16 * t.volume ^ 2 =
        4 * (sideA t * sideB t * Real.sin (∠ (t.points 0) (t.points 2) (t.points 1))) ^ 2 := by
      rw [hsin_sq]
      ring
    _ = 4 * sideA t ^ 2 * sideB t ^ 2 *
          (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) ^ 2 +
            Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) ^ 2) -
          (2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1))) ^ 2 := by
      ring
    _ = 4 * sideA t ^ 2 * sideB t ^ 2 * 1 - (sideA t ^ 2 + sideB t ^ 2 - sideC t ^ 2) ^ 2 := by
      rw [hsc, hcos_eq]
    _ = 2 * sideA t ^ 2 * sideB t ^ 2 + 2 * sideA t ^ 2 * sideC t ^ 2 +
          2 * sideB t ^ 2 * sideC t ^ 2 -
          sideA t ^ 4 - sideB t ^ 4 - sideC t ^ 4 := by
      ring

/-- Heron's formula $\Delta^2 = s(s - a)(s - b)(s - c)$ for the area
$\Delta = t.\mathrm{volume}$. -/
theorem heron_volume_sq (t : Triangle ℝ P) :
    t.volume ^ 2 =
      semiperimeter t * (semiperimeter t - sideA t) * (semiperimeter t - sideB t) *
        (semiperimeter t - sideC t) := by
  have h16 := sixteen_mul_volume_sq t
  have h_alg :
      16 *
        (2⁻¹ * (sideA t + sideB t + sideC t) *
          (2⁻¹ * (sideA t + sideB t + sideC t) - sideA t) *
          (2⁻¹ * (sideA t + sideB t + sideC t) - sideB t) *
          (2⁻¹ * (sideA t + sideB t + sideC t) - sideC t)) =
      2 * sideA t ^ 2 * sideB t ^ 2 + 2 * sideA t ^ 2 * sideC t ^ 2 +
        2 * sideB t ^ 2 * sideC t ^ 2 - sideA t ^ 4 - sideB t ^ 4 - sideC t ^ 4 := by
    ring
  rw [semiperimeter_def]
  linarith

/-- Inverse altitude identity $(t.\mathrm{height}\,0)^{-1} = \frac{a}{2\Delta}$. -/
theorem inv_height_zero_eq (t : Triangle ℝ P) :
    (t.height 0)⁻¹ = sideA t / (2 * t.volume) := by
  have hv :=
    t.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  rw [← sideA_def] at hv
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (sideA_pos t).ne']
  linarith

/-- Inverse altitude identity $(t.\mathrm{height}\,1)^{-1} = \frac{b}{2\Delta}$. -/
theorem inv_height_one_eq (t : Triangle ℝ P) :
    (t.height 1)⁻¹ = sideB t / (2 * t.volume) := by
  have hv :=
    t.volume_eq_height_mul (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
  rw [← sideB_def] at hv
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (sideB_pos t).ne']
  linarith

/-- Inverse altitude identity $(t.\mathrm{height}\,2)^{-1} = \frac{c}{2\Delta}$. -/
theorem inv_height_two_eq (t : Triangle ℝ P) :
    (t.height 2)⁻¹ = sideC t / (2 * t.volume) := by
  have hv :=
    t.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
  rw [← sideC_def] at hv
  rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (sideC_pos t).ne']
  linarith

/-- Inradius identity $r = \frac{\Delta}{s}$. -/
theorem inradius_eq_volume_div_semiperimeter (t : Triangle ℝ P) :
    t.inradius = t.volume / semiperimeter t := by
  rw [t.inradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [Simplex.excenterWeightsUnnorm_empty_apply, inv_height_zero_eq, inv_height_one_eq,
    inv_height_two_eq]
  have hsum :
      sideA t / (2 * t.volume) + sideB t / (2 * t.volume) + sideC t / (2 * t.volume) =
        semiperimeter t / t.volume := by
    rw [semiperimeter_def]
    ring
  rw [hsum, inv_div, abs_of_pos (div_pos t.volume_pos (semiperimeter_pos t))]

/-- Exradius opposite $C$ identity $r_c = \frac{\Delta}{s - c}$. -/
theorem exradius_singleton_two_eq (t : Triangle ℝ P) :
    t.exradius {2} = t.volume / (semiperimeter t - sideC t) := by
  rw [t.exradius_eq_abs_inv_sum, Fin.sum_univ_three]
  have h0 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h2 : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)) := by decide
  simp only [Simplex.excenterWeightsUnnorm, h0, h1, h2, ↓reduceIte, one_mul, neg_mul,
    inv_height_zero_eq, inv_height_one_eq, inv_height_two_eq]
  have hsum :
      sideA t / (2 * t.volume) + sideB t / (2 * t.volume) + -(sideC t / (2 * t.volume)) =
        (semiperimeter t - sideC t) / t.volume := by
    rw [semiperimeter_def]
    ring
  rw [hsum, inv_div, abs_of_pos (div_pos t.volume_pos (semiperimeter_sub_sideC_pos t))]

/-- Circumradius identity $R = \frac{abc}{4\Delta}$, proved via circumcenter barycentric
coordinates and inner products with $\mathbf{u}, \mathbf{v}, \mathbf{w}$. -/
theorem circumradius_eq_mul_sides_div_four_volume (t : Triangle ℝ P) :
    t.circumradius = sideA t * sideB t * sideC t / (4 * t.volume) := by
  obtain ⟨w, hw_sum, hw_eq⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype t.circumcenter_mem_affineSpan
  have hw_vsub : w 0 • vecA t + w 1 • vecB t + w 2 • vecC t = 0 := by
    have h0 :=
      (Finset.univ : Finset (Fin 3)).sum_smul_vsub_const_eq_affineCombination_vsub
        w t.points t.circumcenter hw_sum
    rw [Fin.sum_univ_three] at h0
    rw [vecA_def, vecB_def, vecC_def, h0, ← hw_eq, vsub_self]
  have hw_sum3 : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three] using hw_sum
  have hba : ⟪vecB t, vecA t⟫ = ⟪vecA t, vecB t⟫ := real_inner_comm _ _
  have hca : ⟪vecC t, vecA t⟫ = ⟪vecA t, vecC t⟫ := real_inner_comm _ _
  have hcb : ⟪vecC t, vecB t⟫ = ⟪vecB t, vecC t⟫ := real_inner_comm _ _
  have hiA : ⟪w 0 • vecA t + w 1 • vecB t + w 2 • vecC t, vecA t⟫ = 0 := by
    rw [hw_vsub, inner_zero_left]
  have hiB : ⟪w 0 • vecA t + w 1 • vecB t + w 2 • vecC t, vecB t⟫ = 0 := by
    rw [hw_vsub, inner_zero_left]
  have hiC : ⟪w 0 • vecA t + w 1 • vecB t + w 2 • vecC t, vecC t⟫ = 0 := by
    rw [hw_vsub, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_vecA,
    norm_vecB, norm_vecC] at hiA hiB hiC
  rw [hba, hca, inner_vecA_vecB, inner_vecA_vecC] at hiA
  rw [hcb, inner_vecA_vecB, inner_vecB_vecC] at hiB
  rw [inner_vecA_vecC, inner_vecB_vecC] at hiC
  have eq1 : sideC t ^ 2 * w 1 + sideB t ^ 2 * w 2 = 2 * t.circumradius ^ 2 := by
    linear_combination -2 * hiA + 2 * t.circumradius ^ 2 * hw_sum3
  have eq2 : sideC t ^ 2 * w 0 + sideA t ^ 2 * w 2 = 2 * t.circumradius ^ 2 := by
    linear_combination -2 * hiB + 2 * t.circumradius ^ 2 * hw_sum3
  have eq3 : sideB t ^ 2 * w 0 + sideA t ^ 2 * w 1 = 2 * t.circumradius ^ 2 := by
    linear_combination -2 * hiC + 2 * t.circumradius ^ 2 * hw_sum3
  have ha_ne : sideA t ≠ 0 := (sideA_pos t).ne'
  have hb_ne : sideB t ≠ 0 := (sideB_pos t).ne'
  have hc_ne : sideC t ≠ 0 := (sideC_pos t).ne'
  have hw0 :
      w 0 = t.circumradius ^ 2 * (sideB t ^ 2 + sideC t ^ 2 - sideA t ^ 2) /
        (sideB t ^ 2 * sideC t ^ 2) := by
    have hlin : 2 * sideB t ^ 2 * sideC t ^ 2 * w 0 =
        2 * t.circumradius ^ 2 * (sideB t ^ 2 + sideC t ^ 2 - sideA t ^ 2) := by
      linear_combination -sideA t ^ 2 * eq1 + sideB t ^ 2 * eq2 + sideC t ^ 2 * eq3
    field_simp at hlin ⊢
    linarith
  have hw1 :
      w 1 = t.circumradius ^ 2 * (sideA t ^ 2 + sideC t ^ 2 - sideB t ^ 2) /
        (sideA t ^ 2 * sideC t ^ 2) := by
    have hlin : 2 * sideA t ^ 2 * sideC t ^ 2 * w 1 =
        2 * t.circumradius ^ 2 * (sideA t ^ 2 + sideC t ^ 2 - sideB t ^ 2) := by
      linear_combination sideA t ^ 2 * eq1 - sideB t ^ 2 * eq2 + sideC t ^ 2 * eq3
    field_simp at hlin ⊢
    linarith
  have hw2 :
      w 2 = t.circumradius ^ 2 * (sideA t ^ 2 + sideB t ^ 2 - sideC t ^ 2) /
        (sideA t ^ 2 * sideB t ^ 2) := by
    have hlin : 2 * sideA t ^ 2 * sideB t ^ 2 * w 2 =
        2 * t.circumradius ^ 2 * (sideA t ^ 2 + sideB t ^ 2 - sideC t ^ 2) := by
      linear_combination sideA t ^ 2 * eq1 + sideB t ^ 2 * eq2 - sideC t ^ 2 * eq3
    field_simp at hlin ⊢
    linarith
  have h16 := sixteen_mul_volume_sq t
  have hsq : (4 * t.volume * t.circumradius) ^ 2 = (sideA t * sideB t * sideC t) ^ 2 := by
    have hsum_id : w 0 + w 1 + w 2 = 1 := hw_sum3
    rw [hw0, hw1, hw2] at hsum_id
    field_simp at hsum_id
    calc
      (4 * t.volume * t.circumradius) ^ 2 = (16 * t.volume ^ 2) * t.circumradius ^ 2 := by ring
      _ = t.circumradius ^ 2 *
            (sideA t ^ 2 * (sideB t ^ 2 + sideC t ^ 2 - sideA t ^ 2) +
              sideB t ^ 2 * (sideA t ^ 2 + sideC t ^ 2 - sideB t ^ 2) +
              sideC t ^ 2 * (sideA t ^ 2 + sideB t ^ 2 - sideC t ^ 2)) := by
          rw [h16]
          ring
      _ = (sideA t * sideB t * sideC t) ^ 2 := by linarith
  have hpos_lhs : 0 ≤ 4 * t.volume * t.circumradius := by
    have := t.volume_pos
    have := t.circumradius_pos
    positivity
  have hpos_rhs : 0 ≤ sideA t * sideB t * sideC t := by
    have := sideA_pos t
    have := sideB_pos t
    have := sideC_pos t
    positivity
  have heq : 4 * t.volume * t.circumradius = sideA t * sideB t * sideC t := by
    nlinarith
  rw [eq_div_iff (by have := t.volume_pos; positivity)]
  linarith

/-- Product identity $r R = \frac{abc}{4s}$. -/
theorem inradius_mul_circumradius (t : Triangle ℝ P) :
    t.inradius * t.circumradius = sideA t * sideB t * sideC t / (4 * semiperimeter t) := by
  rw [inradius_eq_volume_div_semiperimeter, circumradius_eq_mul_sides_div_four_volume]
  have hv : t.volume ≠ 0 := t.volume_pos.ne'
  have hs : semiperimeter t ≠ 0 := (semiperimeter_pos t).ne'
  field_simp

/-- Product identity $r_c R = \frac{abc}{4(s - c)}$. -/
theorem exradius_singleton_two_mul_circumradius (t : Triangle ℝ P) :
    t.exradius {2} * t.circumradius =
      sideA t * sideB t * sideC t / (4 * (semiperimeter t - sideC t)) := by
  rw [exradius_singleton_two_eq, circumradius_eq_mul_sides_div_four_volume]
  have hv : t.volume ≠ 0 := t.volume_pos.ne'
  have hsc : semiperimeter t - sideC t ≠ 0 := (semiperimeter_sub_sideC_pos t).ne'
  field_simp

end HeronAndRadii

end Papers.arxiv_1610_03962
