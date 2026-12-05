module

/- Source paper attribution (adapted work):
   Adapted from: Sethupathy Subramanian, Udaya Kumar, "Stable Galerkin Finite Element Scheme for
   the Simulation of Problems Involving Conductors Moving Rectilinearly in Magnetic Fields",
   arXiv:1608.01185v2 (2016; revised 2026-06-04), https://arxiv.org/abs/1608.01185,
   DOI: 10.1049/iet-smt.2016.0162.
   Copyright: Postprint subject to Institution of Engineering and Technology Copyright
   (Copyright (c) 2016 the author(s) / IET); licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source text; no endorsement
   by the original authors or copyright holder is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import Papers.arxiv_1608_01185.GoverningEquations
public import Papers.arxiv_1608_01185.Scheme1D

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dimensional `Q_1` Bilinear Weak-Form Finite Element Assembly

Formalization of the 2D `Q_1` quadrilateral weak-form assembly in Section 2.2 of Subramanian–Kumar
(`arXiv:1608.01185v2`, lines 173–252):

1. **Bilinear cell interpolants and elemental flux averaging (Eq. (28))**:
   zero-boundary interior extension `Papers.arxiv_1608_01185.extNodal2D`, cell-local `Q_1`
   bilinear interpolant `Papers.arxiv_1608_01185.q1CellInterp2D` and its derivatives, 4-node
   elemental average `Papers.arxiv_1608_01185.elementalAvg2D`, cell flux conservation
   `Papers.arxiv_1608_01185.fluxConservation_q1Cell2D`, and global-to-cell nodal consistency
   `Papers.arxiv_1608_01185.q1CellInterp2D_extNodal2D`.
2. **Discrete 9-point stencils and exact cell-by-cell assembly**:
   real 9-point stencils `Papers.arxiv_1608_01185.stencilS1Real` through
   `Papers.arxiv_1608_01185.stencilN1Real`, exact iterated `intervalIntegral` weak-form operators
   (`Papers.arxiv_1608_01185.weakStiff2D`–`Papers.arxiv_1608_01185.weakAvgMass2D`),
   weak-form-to-stencil equivalences for Eqs. (15), (21)–(22), and (29)–(30), and Kronecker matrix
   equivalence with `Matrix.q1Stiffness2D` and `Matrix.q1Mass2D`.

## Main declarations

* `Papers.arxiv_1608_01185.extNodal2D`, `Papers.arxiv_1608_01185.q1CellInterp2D`,
  `Papers.arxiv_1608_01185.q1CellInterpDz2D`, `Papers.arxiv_1608_01185.q1CellInterpDy2D`,
  `Papers.arxiv_1608_01185.q1CellInterpDyz2D`, `Papers.arxiv_1608_01185.elementalAvg2D`,
  `Papers.arxiv_1608_01185.fluxConservation_q1Cell2D`,
  `Papers.arxiv_1608_01185.q1CellInterp2D_extNodal2D`.
* `Papers.arxiv_1608_01185.stencilS1Real`, `Papers.arxiv_1608_01185.stencilQ2Real`,
  `Papers.arxiv_1608_01185.stencilS2Real`, `Papers.arxiv_1608_01185.stencilS3Real`,
  `Papers.arxiv_1608_01185.stencilQ1Real`, `Papers.arxiv_1608_01185.stencilM1Real`,
  `Papers.arxiv_1608_01185.stencilR1Real`, `Papers.arxiv_1608_01185.stencilN1Real`.
* `Papers.arxiv_1608_01185.weakStiff2D`, `Papers.arxiv_1608_01185.weakConvZ2D`,
  `Papers.arxiv_1608_01185.weakConvY2D`, `Papers.arxiv_1608_01185.weakMixedYZ2D`,
  `Papers.arxiv_1608_01185.weakStiffY2D`, `Papers.arxiv_1608_01185.weakMass2D`,
  `Papers.arxiv_1608_01185.weakAvgIBPY2D`, `Papers.arxiv_1608_01185.weakAvgMass2D`.
* `Papers.arxiv_1608_01185.weakForm2DAz_eq`,
  `Papers.arxiv_1608_01185.weakForm2DPhi_galerkin_eq`,
  `Papers.arxiv_1608_01185.weakForm2DPhi_proposed_eq`,
  `Papers.arxiv_1608_01185.weakForm2DAy_galerkin_eq`,
  `Papers.arxiv_1608_01185.weakForm2DAy_proposed_eq`,
  `Papers.arxiv_1608_01185.weakStiff2D_and_weakMass2D_eq_matrix`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Section 2.2 (lines 173–252):
GFEM quadrilateral discretization Eq. (15) (lines 175–179), coupled 2D stencil coefficients
(Eqs. (19)–(20) and (23)–(26), lines 203–219), 4-node elemental average Eq. (28) (line 238), and
proposed 2D RHS stencils (Eqs. (31)–(32), lines 250–251).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

open Matrix MeasureTheory
open scoped intervalIntegral Kronecker Matrix

section WeakForm2D

/-- Zero-boundary extension of an interior 2D nodal vector `u : Fin m × Fin m → ℝ` to
`ℕ → ℕ → ℝ`. -/
def extNodal2D {m : ℕ} (u : Fin m × Fin m → ℝ) (n l : ℕ) : ℝ :=
  if h : (1 ≤ n ∧ n ≤ m) ∧ (1 ≤ l ∧ l ≤ m) then u (⟨n - 1, by omega⟩, ⟨l - 1, by omega⟩) else 0

theorem extNodal2D_def {m : ℕ} (u : Fin m × Fin m → ℝ) (n l : ℕ) :
    extNodal2D u n l =
      if h : (1 ≤ n ∧ n ≤ m) ∧ (1 ≤ l ∧ l ≤ m) then
        u (⟨n - 1, by omega⟩, ⟨l - 1, by omega⟩)
      else 0 := rfl

@[simp, grind =]
theorem extNodal2D_zero_left {m : ℕ} (u : Fin m × Fin m → ℝ) (l : ℕ) : extNodal2D u 0 l = 0 := by
  simp [extNodal2D_def]

@[simp, grind =]
theorem extNodal2D_zero_right {m : ℕ} (u : Fin m × Fin m → ℝ) (n : ℕ) : extNodal2D u n 0 = 0 := by
  simp [extNodal2D_def]

@[simp, grind =]
theorem extNodal2D_succ_node {m : ℕ} (u : Fin m × Fin m → ℝ) (i j : Fin m) :
    extNodal2D u (i.1 + 1) (j.1 + 1) = u (i, j) := by
  rw [extNodal2D_def]; split_ifs with h
  · rfl
  · exact absurd ⟨⟨by omega, i.isLt⟩, ⟨by omega, j.isLt⟩⟩ h

@[simp, grind =]
theorem extNodal2D_add_one_left {m : ℕ} (u : Fin m × Fin m → ℝ) (l : ℕ) :
    extNodal2D u (m + 1) l = 0 := by
  simp [extNodal2D_def]

@[simp, grind =]
theorem extNodal2D_add_one_right {m : ℕ} (u : Fin m × Fin m → ℝ) (n : ℕ) :
    extNodal2D u n (m + 1) = 0 := by
  simp [extNodal2D_def]

/-- Cell-local 2D `Q_1` bilinear nodal interpolant on cell `(k, l)`. -/
noncomputable def q1CellInterp2D (u : ℕ → ℕ → ℝ) (k l : ℕ) (z₀ y₀ Δz Δy z y : ℝ) : ℝ :=
  u k l * (leftHat1D k z₀ Δz z * leftHat1D l y₀ Δy y) +
    u (k + 1) l * (rightHat1D k z₀ Δz z * leftHat1D l y₀ Δy y) +
    u k (l + 1) * (leftHat1D k z₀ Δz z * rightHat1D l y₀ Δy y) +
    u (k + 1) (l + 1) * (rightHat1D k z₀ Δz z * rightHat1D l y₀ Δy y)

theorem q1CellInterp2D_def (u : ℕ → ℕ → ℝ) (k l : ℕ) (z₀ y₀ Δz Δy z y : ℝ) :
    q1CellInterp2D u k l z₀ y₀ Δz Δy z y =
      u k l * (leftHat1D k z₀ Δz z * leftHat1D l y₀ Δy y) +
        u (k + 1) l * (rightHat1D k z₀ Δz z * leftHat1D l y₀ Δy y) +
        u k (l + 1) * (leftHat1D k z₀ Δz z * rightHat1D l y₀ Δy y) +
        u (k + 1) (l + 1) * (rightHat1D k z₀ Δz z * rightHat1D l y₀ Δy y) := rfl

/-- Constant-in-`z` cell-local `z`-derivative `∂_z (q1CellInterp2D u)` on cell `(k, l)`. -/
noncomputable def q1CellInterpDz2D (u : ℕ → ℕ → ℝ) (k l : ℕ) (y₀ Δz Δy y : ℝ) : ℝ :=
  ((u (k + 1) l - u k l) / Δz) * leftHat1D l y₀ Δy y +
    ((u (k + 1) (l + 1) - u k (l + 1)) / Δz) * rightHat1D l y₀ Δy y

theorem q1CellInterpDz2D_def (u : ℕ → ℕ → ℝ) (k l : ℕ) (y₀ Δz Δy y : ℝ) :
    q1CellInterpDz2D u k l y₀ Δz Δy y =
      ((u (k + 1) l - u k l) / Δz) * leftHat1D l y₀ Δy y +
        ((u (k + 1) (l + 1) - u k (l + 1)) / Δz) * rightHat1D l y₀ Δy y := rfl

/-- Constant-in-`y` cell-local `y`-derivative `∂_y (q1CellInterp2D u)` on cell `(k, l)`. -/
noncomputable def q1CellInterpDy2D (u : ℕ → ℕ → ℝ) (k l : ℕ) (z₀ Δz Δy z : ℝ) : ℝ :=
  ((u k (l + 1) - u k l) / Δy) * leftHat1D k z₀ Δz z +
    ((u (k + 1) (l + 1) - u (k + 1) l) / Δy) * rightHat1D k z₀ Δz z

theorem q1CellInterpDy2D_def (u : ℕ → ℕ → ℝ) (k l : ℕ) (z₀ Δz Δy z : ℝ) :
    q1CellInterpDy2D u k l z₀ Δz Δy z =
      ((u k (l + 1) - u k l) / Δy) * leftHat1D k z₀ Δz z +
        ((u (k + 1) (l + 1) - u (k + 1) l) / Δy) * rightHat1D k z₀ Δz z := rfl

/-- Cell-local mixed partial derivative `∂_{yz} (q1CellInterp2D u)` on cell `(k, l)`. -/
noncomputable def q1CellInterpDyz2D (u : ℕ → ℕ → ℝ) (k l : ℕ) (Δz Δy : ℝ) : ℝ :=
  (u (k + 1) (l + 1) - u k (l + 1) - u (k + 1) l + u k l) / (Δz * Δy)

theorem q1CellInterpDyz2D_def (u : ℕ → ℕ → ℝ) (k l : ℕ) (Δz Δy : ℝ) :
    q1CellInterpDyz2D u k l Δz Δy =
      (u (k + 1) (l + 1) - u k (l + 1) - u (k + 1) l + u k l) / (Δz * Δy) := rfl

/-- Four-node elemental arithmetic average:
`B_{e1} = (B_{k,l} + B_{k+1,l} + B_{k,l+1} + B_{k+1,l+1}) / 4`. -/
noncomputable def elementalAvg2D (B : ℕ → ℕ → ℝ) (k l : ℕ) : ℝ :=
  (B k l + B (k + 1) l + B k (l + 1) + B (k + 1) (l + 1)) / 4

theorem elementalAvg2D_def (B : ℕ → ℕ → ℝ) (k l : ℕ) :
    elementalAvg2D B k l = (B k l + B (k + 1) l + B k (l + 1) + B (k + 1) (l + 1)) / 4 := rfl

@[simp, grind =]
theorem elementalAvg2D_apply (B : ℕ → ℕ → ℝ) (k l : ℕ) :
    elementalAvg2D B k l = (B k l + B (k + 1) l + B k (l + 1) + B (k + 1) (l + 1)) / 4 := rfl

private lemma integral_leftHat1D_loc (k : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1), leftHat1D k x₀ h x = h / 2 := by
  rw [gridNode1D_succ]; simp only [leftHat1D_def, gridNode1D_succ]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) _,
    sub_self, add_sub_cancel_left, integral_id]; field_simp [hh]; ring

private lemma integral_rightHat1D_loc (k : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1), rightHat1D k x₀ h x = h / 2 := by
  rw [gridNode1D_succ]; simp only [rightHat1D_def]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) _,
    sub_self, add_sub_cancel_left, integral_id]; field_simp [hh]; ring

private lemma continuous_leftHat1D_loc (k : ℕ) (x₀ h : ℝ) : Continuous (leftHat1D k x₀ h) := by
  rw [show leftHat1D k x₀ h = fun x ↦ (gridNode1D x₀ h (k + 1) - x) / h from
    funext (leftHat1D_def k x₀ h)]
  fun_prop

private lemma continuous_rightHat1D_loc (k : ℕ) (x₀ h : ℝ) : Continuous (rightHat1D k x₀ h) := by
  rw [show rightHat1D k x₀ h = fun x ↦ (x - gridNode1D x₀ h k) / h from
    funext (rightHat1D_def k x₀ h)]
  fun_prop

private lemma integral_hat_combo_loc (k : ℕ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (a b c d : ℝ) :
    ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1),
      (a * leftHat1D k x₀ h x + b * rightHat1D k x₀ h x) *
        (c * leftHat1D k x₀ h x + d * rightHat1D k x₀ h x) =
      h * (a * c / 3 + (a * d + b * c) / 6 + b * d / 3) := by
  have iLL : ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1),
      leftHat1D k x₀ h x * leftHat1D k x₀ h x = h / 3 := by
    rw [gridNode1D_succ, show (fun x ↦ leftHat1D k x₀ h x * leftHat1D k x₀ h x) =
        fun x ↦ (gridNode1D x₀ h k + h - x) ^ 2 / h ^ 2 by
      ext x; simp only [leftHat1D_def, gridNode1D_succ]; ring,
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) _,
      sub_self, add_sub_cancel_left, integral_pow]; field_simp [hh]; ring
  have iRR : ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1),
      rightHat1D k x₀ h x * rightHat1D k x₀ h x = h / 3 := by
    rw [gridNode1D_succ, show (fun x ↦ rightHat1D k x₀ h x * rightHat1D k x₀ h x) =
        fun x ↦ (x - gridNode1D x₀ h k) ^ 2 / h ^ 2 by
      ext x; simp only [rightHat1D_def]; ring,
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) _,
      sub_self, add_sub_cancel_left, integral_pow]; field_simp [hh]; ring
  have iLR : ∫ x in gridNode1D x₀ h k..gridNode1D x₀ h (k + 1),
      leftHat1D k x₀ h x * rightHat1D k x₀ h x = h / 6 := by
    have hc1 : Continuous fun u : ℝ ↦ h * u := by fun_prop
    have hc2 : Continuous fun u : ℝ ↦ u ^ 2 := by fun_prop
    rw [gridNode1D_succ, show (fun x ↦ leftHat1D k x₀ h x * rightHat1D k x₀ h x) =
        fun x ↦ (h * (x - gridNode1D x₀ h k) - (x - gridNode1D x₀ h k) ^ 2) / h ^ 2 by
      ext x; simp only [leftHat1D_def, rightHat1D_def, gridNode1D_succ]; ring,
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun u ↦ h * u - u ^ 2) _,
      sub_self, add_sub_cancel_left,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]; field_simp [hh]; ring
  have hL := continuous_leftHat1D_loc k x₀ h
  have hR := continuous_rightHat1D_loc k x₀ h
  let f₁ : ℝ → ℝ := fun x ↦ (a * c) * (leftHat1D k x₀ h x * leftHat1D k x₀ h x)
  let f₂ : ℝ → ℝ := fun x ↦ (a * d + b * c) * (leftHat1D k x₀ h x * rightHat1D k x₀ h x)
  let f₃ : ℝ → ℝ := fun x ↦ (b * d) * (rightHat1D k x₀ h x * rightHat1D k x₀ h x)
  have i₁ : IntervalIntegrable f₁ volume (gridNode1D x₀ h k) (gridNode1D x₀ h (k + 1)) :=
    (continuous_const.mul (hL.mul hL)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable f₂ volume (gridNode1D x₀ h k) (gridNode1D x₀ h (k + 1)) :=
    (continuous_const.mul (hL.mul hR)).intervalIntegrable _ _
  have i₃ : IntervalIntegrable f₃ volume (gridNode1D x₀ h k) (gridNode1D x₀ h (k + 1)) :=
    (continuous_const.mul (hR.mul hR)).intervalIntegrable _ _
  rw [show (fun x ↦ (a * leftHat1D k x₀ h x + b * rightHat1D k x₀ h x) *
      (c * leftHat1D k x₀ h x + d * rightHat1D k x₀ h x)) = fun x ↦ f₁ x + f₂ x + f₃ x by
    ext x; dsimp only [f₁, f₂, f₃]; ring,
    intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂]
  dsimp only [f₁, f₂, f₃]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, iLL, iLR, iRR]; ring

private lemma integral_q1CellInterp2D_sep (B : ℕ → ℕ → ℝ) (k l : ℕ) (z₀ y₀ : ℝ)
    {Δz Δy : ℝ} (hΔz : Δz ≠ 0) (hΔy : Δy ≠ 0) (c₁ c₂ d₁ d₂ : ℝ) :
    (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
      ∫ y in gridNode1D y₀ Δy l..gridNode1D y₀ Δy (l + 1),
        q1CellInterp2D B k l z₀ y₀ Δz Δy z y *
          ((c₁ * leftHat1D k z₀ Δz z + c₂ * rightHat1D k z₀ Δz z) *
            (d₁ * leftHat1D l y₀ Δy y + d₂ * rightHat1D l y₀ Δy y))) =
      Δz * Δy *
        ((B k l * c₁ / 3 + (B k l * c₂ + B (k + 1) l * c₁) / 6 + B (k + 1) l * c₂ / 3) *
            (d₁ / 3 + d₂ / 6) +
          (B k (l + 1) * c₁ / 3 + (B k (l + 1) * c₂ + B (k + 1) (l + 1) * c₁) / 6 +
              B (k + 1) (l + 1) * c₂ / 3) *
            (d₁ / 6 + d₂ / 3)) := by
  have hLz := continuous_leftHat1D_loc k z₀ Δz
  have hRz := continuous_rightHat1D_loc k z₀ Δz
  have hLy := continuous_leftHat1D_loc l y₀ Δy
  have hRy := continuous_rightHat1D_loc l y₀ Δy
  let fz : ℝ → ℝ := fun z ↦ c₁ * leftHat1D k z₀ Δz z + c₂ * rightHat1D k z₀ Δz z
  let gy : ℝ → ℝ := fun y ↦ d₁ * leftHat1D l y₀ Δy y + d₂ * rightHat1D l y₀ Δy y
  let A : ℝ → ℝ := fun z ↦ (B k l * leftHat1D k z₀ Δz z + B (k + 1) l * rightHat1D k z₀ Δz z) * fz z
  let C : ℝ → ℝ :=
    fun z ↦ (B k (l + 1) * leftHat1D k z₀ Δz z + B (k + 1) (l + 1) * rightHat1D k z₀ Δz z) * fz z
  have hfz : Continuous fz := (continuous_const.mul hLz).add (continuous_const.mul hRz)
  have hgy : Continuous gy := (continuous_const.mul hLy).add (continuous_const.mul hRy)
  let Iy₁ : ℝ := ∫ y in gridNode1D y₀ Δy l..gridNode1D y₀ Δy (l + 1), leftHat1D l y₀ Δy y * gy y
  let Iy₂ : ℝ := ∫ y in gridNode1D y₀ Δy l..gridNode1D y₀ Δy (l + 1), rightHat1D l y₀ Δy y * gy y
  have hin : ∀ z, (∫ y in gridNode1D y₀ Δy l..gridNode1D y₀ Δy (l + 1),
      q1CellInterp2D B k l z₀ y₀ Δz Δy z y * (fz z * gy y)) = A z * Iy₁ + C z * Iy₂ :=
    fun z ↦ by
      have i1 : IntervalIntegrable (fun y ↦ A z * (leftHat1D l y₀ Δy y * gy y))
          volume (gridNode1D y₀ Δy l) (gridNode1D y₀ Δy (l + 1)) :=
        (continuous_const.mul (hLy.mul hgy)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun y ↦ C z * (rightHat1D l y₀ Δy y * gy y))
          volume (gridNode1D y₀ Δy l) (gridNode1D y₀ Δy (l + 1)) :=
        (continuous_const.mul (hRy.mul hgy)).intervalIntegrable _ _
      rw [show (fun y ↦ q1CellInterp2D B k l z₀ y₀ Δz Δy z y * (fz z * gy y)) = fun y ↦
          A z * (leftHat1D l y₀ Δy y * gy y) + C z * (rightHat1D l y₀ Δy y * gy y) by
        ext y; dsimp only [A, C]; rw [q1CellInterp2D_def]; ring,
        intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  change (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
    ∫ y in gridNode1D y₀ Δy l..gridNode1D y₀ Δy (l + 1),
      q1CellInterp2D B k l z₀ y₀ Δz Δy z y * (fz z * gy y)) = _
  simp_rw [hin]
  have hA : Continuous A := ((continuous_const.mul hLz).add (continuous_const.mul hRz)).mul hfz
  have hC : Continuous C := ((continuous_const.mul hLz).add (continuous_const.mul hRz)).mul hfz
  rw [intervalIntegral.integral_add
      ((hA.mul_const Iy₁).intervalIntegrable _ _) ((hC.mul_const Iy₂).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have hz := integral_hat_combo_loc k z₀ hΔz (B k l) (B (k + 1) l) c₁ c₂
  have hz' := integral_hat_combo_loc k z₀ hΔz (B k (l + 1)) (B (k + 1) (l + 1)) c₁ c₂
  have hy₁ := integral_hat_combo_loc l y₀ hΔy 1 0 d₁ d₂
  have hy₂ := integral_hat_combo_loc l y₀ hΔy 0 1 d₁ d₂
  simp only [zero_mul, one_mul, zero_add, add_zero] at hy₁ hy₂
  have hAz : (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), A z) =
      Δz * (B k l * c₁ / 3 + (B k l * c₂ + B (k + 1) l * c₁) / 6 + B (k + 1) l * c₂ / 3) := hz
  have hCz : (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), C z) =
      Δz * (B k (l + 1) * c₁ / 3 + (B k (l + 1) * c₂ + B (k + 1) (l + 1) * c₁) / 6 +
        B (k + 1) (l + 1) * c₂ / 3) := hz'
  have hIy₁ : Iy₁ = Δy * (d₁ / 3 + d₂ / 6) := by
    dsimp only [Iy₁, gy]
    simpa only [zero_div, add_zero] using hy₁
  have hIy₂ : Iy₂ = Δy * (d₁ / 6 + d₂ / 3) := by
    dsimp only [Iy₂, gy]
    simpa only [zero_div, zero_add] using hy₂
  rw [hAz, hCz, hIy₁, hIy₂]
  ring

/-- Total flux conservation on any 2D rectangular `Q_1` cell `(k, l)`: the cell integral of the
bilinear interpolant equals `Δz * Δy * elementalAvg2D B k l`. -/
theorem fluxConservation_q1Cell2D (B : ℕ → ℕ → ℝ) (k l : ℕ) (z₀ y₀ : ℝ)
    {Δz Δy : ℝ} (hΔz : Δz ≠ 0) (hΔy : Δy ≠ 0) :
    (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
        ∫ y in gridNode1D y₀ Δy l..gridNode1D y₀ Δy (l + 1),
          q1CellInterp2D B k l z₀ y₀ Δz Δy z y) =
      Δz * Δy * elementalAvg2D B k l := by
  have h1z : ∀ z, 1 * leftHat1D k z₀ Δz z + 1 * rightHat1D k z₀ Δz z = 1 := fun z ↦ by
    simp only [one_mul, leftHat1D_def, rightHat1D_def, gridNode1D_succ]; field_simp [hΔz]; ring
  have h1y : ∀ y, 1 * leftHat1D l y₀ Δy y + 1 * rightHat1D l y₀ Δy y = 1 := fun y ↦ by
    simp only [one_mul, leftHat1D_def, rightHat1D_def, gridNode1D_succ]; field_simp [hΔy]; ring
  have h := integral_q1CellInterp2D_sep B k l z₀ y₀ hΔz hΔy 1 1 1 1
  simp_rw [h1z, h1y, mul_one] at h
  rw [h, elementalAvg2D_apply]; ring

private lemma sum_fin_succ_pair {m : ℕ} (i : Fin m) (f : Fin (m + 1) → ℝ)
    (hf : ∀ k : Fin (m + 1), k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = 0) :
    ∑ k : Fin (m + 1), f k = f i.castSucc + f i.succ := by
  have hne : i.castSucc ≠ i.succ := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (m + 1))))]
  · exact Finset.sum_pair hne
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k (fun h ↦ hk.1 (Fin.ext (by simp [h]))) (fun h ↦ hk.2 (Fin.ext (by simp [h])))

private lemma sum_sum_q1_quad {m : ℕ} (i j : Fin m)
    (F : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hF : ∀ k l : Fin (m + 1),
      (k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 1) ∨ (l.1 ≠ j.1 ∧ l.1 ≠ j.1 + 1) → F k l = 0) :
    ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), F k l =
      F i.castSucc j.castSucc + F i.succ j.castSucc +
        F i.castSucc j.succ + F i.succ j.succ := by
  rw [sum_fin_succ_pair i _ fun k hk1 hk2 ↦
    Finset.sum_eq_zero fun l _ ↦ hF k l (Or.inl ⟨hk1, hk2⟩)]
  rw [sum_fin_succ_pair j _ fun l hl1 hl2 ↦ hF i.castSucc l (Or.inr ⟨hl1, hl2⟩)]
  rw [sum_fin_succ_pair j _ fun l hl1 hl2 ↦ hF i.succ l (Or.inr ⟨hl1, hl2⟩)]
  ring

private lemma cell_z_val_left {m : ℕ} (i : Fin m) (z₀ Δz z : ℝ) :
    cellHat1D i.castSucc i z₀ Δz z = rightHat1D i.1 z₀ Δz z := by
  simp [cellHat1D_def, rightHat1D_def]

private lemma cell_z_val_right {m : ℕ} (i : Fin m) (z₀ Δz z : ℝ) :
    cellHat1D i.succ i z₀ Δz z = leftHat1D (i.1 + 1) z₀ Δz z := by
  simp [cellHat1D_def, leftHat1D_def]

private lemma sum_mul_cellHat1D {m : ℕ} (k : Fin (m + 1)) (x₀ Δz x : ℝ) (v : ℕ → ℝ)
    (hv0 : v 0 = 0) (hvm : v (m + 1) = 0) :
    ∑ i : Fin m, v (i.1 + 1) * cellHat1D k i x₀ Δz x =
      v k.1 * leftHat1D k.1 x₀ Δz x + v (k.1 + 1) * rightHat1D k.1 x₀ Δz x := by
  let L := leftHat1D k.1 x₀ Δz x
  let R := rightHat1D k.1 x₀ Δz x
  have hpt : ∀ i : Fin m, v (i.1 + 1) * cellHat1D k i x₀ Δz x =
      (if i.1 + 1 = k.1 then v k.1 * L else 0) +
        (if i.1 = k.1 then v (k.1 + 1) * R else 0) := fun i ↦ by
    simp only [cellHat1D_def]
    by_cases h1 : i.1 = k.1
    · simp [h1, R, rightHat1D_def]
    · by_cases h2 : i.1 + 1 = k.1
      · simp [h1, h2, L, leftHat1D_def]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib]
  have sL : ∑ i : Fin m, (if i.1 + 1 = k.1 then v k.1 * L else 0) = v k.1 * L := by
    by_cases hk : 1 ≤ k.1
    · let ik : Fin m := ⟨k.1 - 1, by omega⟩
      have hik : ik.1 + 1 = k.1 := by dsimp only [ik]; omega
      rw [Finset.sum_eq_single_of_mem ik (Finset.mem_univ _) fun i _ hi ↦ by
        simp [show i.1 + 1 ≠ k.1 from fun e ↦ hi (Fin.ext (by dsimp only [ik]; omega))],
        ite_eq_left_iff.mpr fun h ↦ absurd hik h]
    · have hk0 : k.1 = 0 := by omega
      rw [hk0, hv0, zero_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by simp
  have sR : ∑ i : Fin m, (if i.1 = k.1 then v (k.1 + 1) * R else 0) = v (k.1 + 1) * R := by
    by_cases hk : k.1 < m
    · let ik : Fin m := ⟨k.1, hk⟩
      rw [Finset.sum_eq_single_of_mem ik (Finset.mem_univ _) fun i _ hi ↦ by
        simp [show i.1 ≠ k.1 from fun e ↦ hi (Fin.ext e)],
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · have hkm : k.1 = m := by omega
      rw [hkm, hvm, zero_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt.ne]
  rw [sL, sR]

/-- On each grid cell `(k, l)`, the global `Q_1` interior basis expansion coincides with the
bilinear cell interpolant `q1CellInterp2D (extNodal2D u)`. -/
theorem q1CellInterp2D_extNodal2D {m : ℕ} (u : Fin m × Fin m → ℝ) (k l : Fin (m + 1))
    (z₀ Δz z y : ℝ) :
    ∑ q : Fin m × Fin m, u q * q1CellVal k l q z₀ Δz z y =
      q1CellInterp2D (extNodal2D u) k.1 l.1 z₀ z₀ Δz Δz z y := by
  simp_rw [q1CellVal_def, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin m, (∑ j : Fin m,
      u (i, j) * (cellHat1D k i z₀ Δz z * cellHat1D l j z₀ Δz y)) =
      cellHat1D k i z₀ Δz z *
        (extNodal2D u (i.1 + 1) l.1 * leftHat1D l.1 z₀ Δz y +
          extNodal2D u (i.1 + 1) (l.1 + 1) * rightHat1D l.1 z₀ Δz y) := fun i ↦ by
    have hmul : ∀ j : Fin m, u (i, j) * (cellHat1D k i z₀ Δz z * cellHat1D l j z₀ Δz y) =
        cellHat1D k i z₀ Δz z * (extNodal2D u (i.1 + 1) (j.1 + 1) * cellHat1D l j z₀ Δz y) :=
      fun j ↦ by rw [extNodal2D_succ_node]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hmul j, ← Finset.mul_sum,
      sum_mul_cellHat1D l z₀ Δz y (extNodal2D u (i.1 + 1))
        (extNodal2D_zero_right u _) (extNodal2D_add_one_right u _)]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
  have hflip : ∀ i : Fin m, cellHat1D k i z₀ Δz z *
      (extNodal2D u (i.1 + 1) l.1 * leftHat1D l.1 z₀ Δz y +
        extNodal2D u (i.1 + 1) (l.1 + 1) * rightHat1D l.1 z₀ Δz y) =
      extNodal2D u (i.1 + 1) l.1 * cellHat1D k i z₀ Δz z * leftHat1D l.1 z₀ Δz y +
        extNodal2D u (i.1 + 1) (l.1 + 1) * cellHat1D k i z₀ Δz z * rightHat1D l.1 z₀ Δz y :=
    fun _ ↦ by ring
  simp_rw [hflip, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_mul_cellHat1D k z₀ Δz z (fun n ↦ extNodal2D u n l.1)
      (extNodal2D_zero_left u _) (extNodal2D_add_one_left u _),
    sum_mul_cellHat1D k z₀ Δz z (fun n ↦ extNodal2D u n (l.1 + 1))
      (extNodal2D_zero_left u _) (extNodal2D_add_one_left u _),
    q1CellInterp2D_def]
  ring

/-! #### Discrete 9-point real stencils (`[S1]`, `[Q2]`, `[S2]`, `[S3]`, `[Q1]`, `[M1]`, `[R1]`,
`[N1]`) -/

/-- Discrete 9-point Laplacian stencil `[S1]` centered at `(i + 1, j + 1)`. -/
def stencilS1Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) + u (i + 1) (j + 2) + u i (j + 2) +
    u (i + 2) (j + 1) - 8 * u (i + 1) (j + 1) + u i (j + 1) +
    u (i + 2) j + u (i + 1) j + u i j

theorem stencilS1Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilS1Real u i j =
      u (i + 2) (j + 2) + u (i + 1) (j + 2) + u i (j + 2) +
        u (i + 2) (j + 1) - 8 * u (i + 1) (j + 1) + u i (j + 1) +
        u (i + 2) j + u (i + 1) j + u i j := rfl

/-- Discrete 9-point `z`-convection stencil `[Q2]` centered at `(i + 1, j + 1)`. -/
def stencilQ2Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) - u i (j + 2) + 4 * u (i + 2) (j + 1) - 4 * u i (j + 1) +
    u (i + 2) j - u i j

theorem stencilQ2Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilQ2Real u i j =
      u (i + 2) (j + 2) - u i (j + 2) + 4 * u (i + 2) (j + 1) - 4 * u i (j + 1) +
        u (i + 2) j - u i j := rfl

/-- Discrete 4-corner mixed-derivative stencil `[S2]` centered at `(i + 1, j + 1)`. -/
def stencilS2Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) - u i (j + 2) - u (i + 2) j + u i j

theorem stencilS2Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilS2Real u i j = u (i + 2) (j + 2) - u i (j + 2) - u (i + 2) j + u i j := rfl

/-- Discrete 9-point `y`-stiffness stencil `[S3]` centered at `(i + 1, j + 1)`. -/
def stencilS3Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) + 4 * u (i + 1) (j + 2) + u i (j + 2) -
    2 * u (i + 2) (j + 1) - 8 * u (i + 1) (j + 1) - 2 * u i (j + 1) +
    u (i + 2) j + 4 * u (i + 1) j + u i j

theorem stencilS3Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilS3Real u i j =
      u (i + 2) (j + 2) + 4 * u (i + 1) (j + 2) + u i (j + 2) -
        2 * u (i + 2) (j + 1) - 8 * u (i + 1) (j + 1) - 2 * u i (j + 1) +
        u (i + 2) j + 4 * u (i + 1) j + u i j := rfl

/-- Discrete 9-point `y`-derivative stencil `[Q1]` centered at `(i + 1, j + 1)`. -/
def stencilQ1Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) + 4 * u (i + 1) (j + 2) + u i (j + 2) -
    u (i + 2) j - 4 * u (i + 1) j - u i j

theorem stencilQ1Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilQ1Real u i j =
      u (i + 2) (j + 2) + 4 * u (i + 1) (j + 2) + u i (j + 2) -
        u (i + 2) j - 4 * u (i + 1) j - u i j := rfl

/-- Discrete 9-point `Q_1` mass stencil `[M1]` centered at `(i + 1, j + 1)`. -/
def stencilM1Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) + 4 * u (i + 1) (j + 2) + u i (j + 2) +
    4 * u (i + 2) (j + 1) + 16 * u (i + 1) (j + 1) + 4 * u i (j + 1) +
    u (i + 2) j + 4 * u (i + 1) j + u i j

theorem stencilM1Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilM1Real u i j =
      u (i + 2) (j + 2) + 4 * u (i + 1) (j + 2) + u i (j + 2) +
        4 * u (i + 2) (j + 1) + 16 * u (i + 1) (j + 1) + 4 * u i (j + 1) +
        u (i + 2) j + 4 * u (i + 1) j + u i j := rfl

/-- Discrete 9-point elemental-average `y`-derivative stencil `[R1]` at `(i + 1, j + 1)`. -/
def stencilR1Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) + 2 * u (i + 1) (j + 2) + u i (j + 2) -
    u (i + 2) j - 2 * u (i + 1) j - u i j

theorem stencilR1Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilR1Real u i j =
      u (i + 2) (j + 2) + 2 * u (i + 1) (j + 2) + u i (j + 2) -
        u (i + 2) j - 2 * u (i + 1) j - u i j := rfl

/-- Discrete 9-point elemental-average mass stencil `[N1]` centered at `(i + 1, j + 1)`. -/
def stencilN1Real (u : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  u (i + 2) (j + 2) + 2 * u (i + 1) (j + 2) + u i (j + 2) +
    2 * u (i + 2) (j + 1) + 4 * u (i + 1) (j + 1) + 2 * u i (j + 1) +
    u (i + 2) j + 2 * u (i + 1) j + u i j

theorem stencilN1Real_def (u : ℕ → ℕ → ℝ) (i j : ℕ) :
    stencilN1Real u i j =
      u (i + 2) (j + 2) + 2 * u (i + 1) (j + 2) + u i (j + 2) +
        2 * u (i + 2) (j + 1) + 4 * u (i + 1) (j + 1) + 2 * u i (j + 1) +
        u (i + 2) j + 2 * u (i + 1) j + u i j := rfl

/-! #### Exact 2D `Q_1` cell-by-cell bilinear weak-form operators -/

/-- Cell-by-cell 2D `Q_1` stiffness assembly `∑ k l, ∬ (∂_z u ∂_z φ_p + ∂_y u ∂_y φ_p) dy dz`. -/
noncomputable def weakStiff2D (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        (q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
            (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y) +
          q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
            (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz))

theorem weakStiff2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakStiff2D m z₀ y₀ Δz u p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            (q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
                (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y) +
              q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
                (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)) := rfl

/-- Cell-by-cell 2D `Q_1` `z`-convection assembly `∑ k l, ∬ (∂_z u) φ_p dy dz`. -/
noncomputable def weakConvZ2D (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y * (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y)

theorem weakConvZ2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakConvZ2D m z₀ y₀ Δz u p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
              (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y) := rfl

/-- Cell-by-cell 2D `Q_1` `y`-derivative assembly `∑ k l, ∬ (∂_y u) φ_p dy dz`. -/
noncomputable def weakConvY2D (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z * (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y)

theorem weakConvY2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakConvY2D m z₀ y₀ Δz u p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
              (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y) := rfl

/-- Cell-by-cell 2D `Q_1` mixed partial assembly `∑ k l, ∬ (∂_{yz} u) φ_p dy dz`. -/
noncomputable def weakMixedYZ2D (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        q1CellInterpDyz2D u k.1 l.1 Δz Δz * (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y)

theorem weakMixedYZ2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakMixedYZ2D m z₀ y₀ Δz u p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            q1CellInterpDyz2D u k.1 l.1 Δz Δz *
              (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y) := rfl

/-- Cell-by-cell 2D `Q_1` `y`-stiffness assembly `∑ k l, ∬ (∂_y u)(∂_y φ_p) dy dz`. -/
noncomputable def weakStiffY2D (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z * (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)

theorem weakStiffY2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakStiffY2D m z₀ y₀ Δz u p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
              (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz) := rfl

/-- Cell-by-cell 2D `Q_1` mass assembly `∑ k l, ∬ B_h φ_p dy dz`. -/
noncomputable def weakMass2D (m : ℕ) (z₀ y₀ Δz : ℝ) (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        q1CellInterp2D B k.1 l.1 z₀ y₀ Δz Δz z y *
          (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y)

theorem weakMass2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakMass2D m z₀ y₀ Δz B p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            q1CellInterp2D B k.1 l.1 z₀ y₀ Δz Δz z y *
              (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y) := rfl

/-- Proposed 2D `Q_1` IBP `y`-derivative RHS `-∑ k l, ∬ elementalAvg2D B k l * (∂_y φ_p) dy dz`. -/
noncomputable def weakAvgIBPY2D (m : ℕ) (z₀ y₀ Δz : ℝ) (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  -∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        elementalAvg2D B k.1 l.1 * (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)

theorem weakAvgIBPY2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakAvgIBPY2D m z₀ y₀ Δz B p =
      -∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            elementalAvg2D B k.1 l.1 *
              (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz) := rfl

/-- Proposed 2D `Q_1` elemental-average mass RHS `∑ k l, ∬ elementalAvg2D B k l * φ_p dy dz`. -/
noncomputable def weakAvgMass2D (m : ℕ) (z₀ y₀ Δz : ℝ) (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) : ℝ :=
  ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        elementalAvg2D B k.1 l.1 * (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y)

theorem weakAvgMass2D_def (m : ℕ) (z₀ y₀ Δz : ℝ) (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakAvgMass2D m z₀ y₀ Δz B p =
      ∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            elementalAvg2D B k.1 l.1 *
              (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y) := rfl

private lemma cellHat1D_eq_zero_of_ne {m : ℕ} {k : Fin (m + 1)} {i : Fin m}
    (h1 : k.1 ≠ i.1) (h2 : k.1 ≠ i.1 + 1) (x₀ Δz x : ℝ) :
    cellHat1D k i x₀ Δz x = 0 := by
  simp [cellHat1D_def, h1.symm, h2.symm]

private lemma cellHatDeriv1D_eq_zero_of_ne {m : ℕ} {k : Fin (m + 1)} {i : Fin m}
    (h1 : k.1 ≠ i.1) (h2 : k.1 ≠ i.1 + 1) (Δz : ℝ) :
    cellHatDeriv1D k i Δz = 0 := by
  simp [cellHatDeriv1D_def, h1.symm, h2.symm]

private lemma sum_sum_q1_hat_prod {m : ℕ} (z₀ y₀ Δz : ℝ) (p : Fin m × Fin m)
    (G : ℕ → ℕ → ℝ → ℝ → ℝ) :
    (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          G k.1 l.1 z y * (cellHat1D k p.1 z₀ Δz z * cellHat1D l p.2 y₀ Δz y)) =
    (∫ z in gridNode1D z₀ Δz p.1.1..gridNode1D z₀ Δz (p.1.1 + 1),
        ∫ y in gridNode1D y₀ Δz p.2.1..gridNode1D y₀ Δz (p.2.1 + 1),
          G p.1.1 p.2.1 z y * (rightHat1D p.1.1 z₀ Δz z * rightHat1D p.2.1 y₀ Δz y)) +
      (∫ z in gridNode1D z₀ Δz (p.1.1 + 1)..gridNode1D z₀ Δz (p.1.1 + 2),
        ∫ y in gridNode1D y₀ Δz p.2.1..gridNode1D y₀ Δz (p.2.1 + 1),
          G (p.1.1 + 1) p.2.1 z y *
            (leftHat1D (p.1.1 + 1) z₀ Δz z * rightHat1D p.2.1 y₀ Δz y)) +
      (∫ z in gridNode1D z₀ Δz p.1.1..gridNode1D z₀ Δz (p.1.1 + 1),
        ∫ y in gridNode1D y₀ Δz (p.2.1 + 1)..gridNode1D y₀ Δz (p.2.1 + 2),
          G p.1.1 (p.2.1 + 1) z y *
            (rightHat1D p.1.1 z₀ Δz z * leftHat1D (p.2.1 + 1) y₀ Δz y)) +
      (∫ z in gridNode1D z₀ Δz (p.1.1 + 1)..gridNode1D z₀ Δz (p.1.1 + 2),
        ∫ y in gridNode1D y₀ Δz (p.2.1 + 1)..gridNode1D y₀ Δz (p.2.1 + 2),
          G (p.1.1 + 1) (p.2.1 + 1) z y *
            (leftHat1D (p.1.1 + 1) z₀ Δz z * leftHat1D (p.2.1 + 1) y₀ Δz y)) := by
  rw [sum_sum_q1_quad p.1 p.2 _ fun k l hc ↦ by
    rcases hc with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
    · simp [cellHat1D_eq_zero_of_ne hk1 hk2]
    · simp [cellHat1D_eq_zero_of_ne hl1 hl2]]
  simp only [cell_z_val_left, cell_z_val_right, Fin.val_castSucc, Fin.val_succ, add_assoc]

private lemma sum_sum_q1_hat_derivY {m : ℕ} (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (p : Fin m × Fin m) (G : ℕ → ℕ → ℝ → ℝ) :
    (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          G k.1 l.1 z * (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)) =
    (∫ z in gridNode1D z₀ Δz p.1.1..gridNode1D z₀ Δz (p.1.1 + 1),
        G p.1.1 p.2.1 z * rightHat1D p.1.1 z₀ Δz z) +
      (∫ z in gridNode1D z₀ Δz (p.1.1 + 1)..gridNode1D z₀ Δz (p.1.1 + 2),
        G (p.1.1 + 1) p.2.1 z * leftHat1D (p.1.1 + 1) z₀ Δz z) -
      (∫ z in gridNode1D z₀ Δz p.1.1..gridNode1D z₀ Δz (p.1.1 + 1),
        G p.1.1 (p.2.1 + 1) z * rightHat1D p.1.1 z₀ Δz z) -
      (∫ z in gridNode1D z₀ Δz (p.1.1 + 1)..gridNode1D z₀ Δz (p.1.1 + 2),
        G (p.1.1 + 1) (p.2.1 + 1) z * leftHat1D (p.1.1 + 1) z₀ Δz z) := by
  rw [sum_sum_q1_quad p.1 p.2 _ fun k l hc ↦ by
    rcases hc with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
    · simp [cellHat1D_eq_zero_of_ne hk1 hk2]
    · simp [cellHatDeriv1D_eq_zero_of_ne hl1 hl2]]
  have hcell : ∀ k l : Fin (m + 1),
      (∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          G k.1 l.1 z * (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)) =
      (∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          G k.1 l.1 z * cellHat1D k p.1 z₀ Δz z) *
        (Δz * cellHatDeriv1D l p.2 Δz) := fun k l ↦ by
    have h1 : ∀ z, (∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        G k.1 l.1 z * (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)) =
        (G k.1 l.1 z * cellHat1D k p.1 z₀ Δz z) * (Δz * cellHatDeriv1D l p.2 Δz) := fun _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self]; ring
    simp_rw [h1, intervalIntegral.integral_mul_const]
  rw [hcell, hcell, hcell, hcell]
  simp only [cellHatDeriv1D_def, Fin.val_castSucc, Fin.val_succ, ite_true,
    show p.2.1 ≠ p.2.1 + 1 by omega, ite_false, cell_z_val_left, cell_z_val_right,
    mul_neg, mul_inv_cancel₀ hΔz]
  ring

private lemma integral_q1CellInterpDz2D_hat_pair (y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (k j : ℕ) :
    (∫ y in gridNode1D y₀ Δz j..gridNode1D y₀ Δz (j + 1),
        q1CellInterpDz2D u k j y₀ Δz Δz y * rightHat1D j y₀ Δz y) =
      ((u (k + 1) j - u k j) + 2 * (u (k + 1) (j + 1) - u k (j + 1))) / 6 ∧
    (∫ y in gridNode1D y₀ Δz (j + 1)..gridNode1D y₀ Δz (j + 2),
        q1CellInterpDz2D u k (j + 1) y₀ Δz Δz y * leftHat1D (j + 1) y₀ Δz y) =
      (2 * (u (k + 1) (j + 1) - u k (j + 1)) + (u (k + 1) (j + 2) - u k (j + 2))) / 6 := by
  simp only [q1CellInterpDz2D_def]
  have i1 := integral_hat_combo_loc j y₀ hΔz
    ((u (k + 1) j - u k j) / Δz) ((u (k + 1) (j + 1) - u k (j + 1)) / Δz) 0 1
  have i2 := integral_hat_combo_loc (j + 1) y₀ hΔz
    ((u (k + 1) (j + 1) - u k (j + 1)) / Δz) ((u (k + 1) (j + 2) - u k (j + 2)) / Δz) 1 0
  simp only [zero_mul, one_mul, zero_add, add_zero] at i1 i2
  simp_rw [show j + 1 + 1 = j + 2 by omega] at i2
  exact ⟨by rw [i1]; field_simp [hΔz]; ring, by rw [i2]; field_simp [hΔz]; ring⟩

private lemma integral_q1CellInterpDy2D_hat_pair (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (i l : ℕ) :
    (∫ z in gridNode1D z₀ Δz i..gridNode1D z₀ Δz (i + 1),
        q1CellInterpDy2D u i l z₀ Δz Δz z * rightHat1D i z₀ Δz z) =
      ((u i (l + 1) - u i l) + 2 * (u (i + 1) (l + 1) - u (i + 1) l)) / 6 ∧
    (∫ z in gridNode1D z₀ Δz (i + 1)..gridNode1D z₀ Δz (i + 2),
        q1CellInterpDy2D u (i + 1) l z₀ Δz Δz z * leftHat1D (i + 1) z₀ Δz z) =
      (2 * (u (i + 1) (l + 1) - u (i + 1) l) + (u (i + 2) (l + 1) - u (i + 2) l)) / 6 := by
  simp only [q1CellInterpDy2D_def]
  have i1 := integral_hat_combo_loc i z₀ hΔz
    ((u i (l + 1) - u i l) / Δz) ((u (i + 1) (l + 1) - u (i + 1) l) / Δz) 0 1
  have i2 := integral_hat_combo_loc (i + 1) z₀ hΔz
    ((u (i + 1) (l + 1) - u (i + 1) l) / Δz) ((u (i + 2) (l + 1) - u (i + 2) l) / Δz) 1 0
  simp only [zero_mul, one_mul, zero_add, add_zero] at i1 i2
  simp_rw [show i + 1 + 1 = i + 2 by omega] at i2
  exact ⟨by rw [i1]; field_simp [hΔz]; ring, by rw [i2]; field_simp [hΔz]; ring⟩

private lemma weakStiffY2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakStiffY2D m z₀ y₀ Δz u p = -(1 / 6 : ℝ) * stencilS3Real u p.1.1 p.2.1 := by
  rw [weakStiffY2D,
    sum_sum_q1_hat_derivY z₀ y₀ hΔz p (fun k l z ↦ q1CellInterpDy2D u k l z₀ Δz Δz z)]
  obtain ⟨hL0, hR0⟩ := integral_q1CellInterpDy2D_hat_pair z₀ hΔz u p.1.1 p.2.1
  obtain ⟨hL1, hR1⟩ := integral_q1CellInterpDy2D_hat_pair z₀ hΔz u p.1.1 (p.2.1 + 1)
  simp_rw [show p.2.1 + 1 + 1 = p.2.1 + 2 by omega] at hL1 hR1
  rw [hL0, hR0, hL1, hR1, stencilS3Real_def]; ring

private lemma weakStiff2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakStiff2D m z₀ y₀ Δz u p = -(1 / 3 : ℝ) * stencilS1Real u p.1.1 p.2.1 := by
  rw [weakStiff2D]
  let A : Fin (m + 1) → Fin (m + 1) → ℝ := fun k l ↦
    ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
      ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y * (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y)
  have hsplit : (∑ k : Fin (m + 1), ∑ l : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          (q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
              (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y) +
            q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
              (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz))) =
      (∑ k, ∑ l, A k l) + weakStiffY2D m z₀ y₀ Δz u p := by
    rw [weakStiffY2D]; simp only [A, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hcA : Continuous fun y : ℝ ↦ q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
        (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y) := by
      unfold q1CellInterpDz2D
      exact ((continuous_const.mul (continuous_leftHat1D_loc l.1 y₀ Δz)).add
        (continuous_const.mul (continuous_rightHat1D_loc l.1 y₀ Δz))).mul
        (continuous_const.mul (continuous_cellHat1D l p.2 y₀ Δz))
    have hin : ∀ z, (∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
        (q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
            (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y) +
          q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
            (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz))) =
        (∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
            (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y)) +
        (∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
            (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz)) := fun z ↦
      intervalIntegral.integral_add
        (hcA.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    simp_rw [hin]
    have hcBz : Continuous fun z : ℝ ↦
        ∫ _y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          q1CellInterpDy2D u k.1 l.1 z₀ Δz Δz z *
            (cellHat1D k p.1 z₀ Δz z * cellHatDeriv1D l p.2 Δz) := by
      simp_rw [intervalIntegral.integral_const, smul_eq_mul]; unfold q1CellInterpDy2D
      exact continuous_const.mul (((continuous_const.mul (continuous_leftHat1D_loc k.1 z₀ Δz)).add
        (continuous_const.mul (continuous_rightHat1D_loc k.1 z₀ Δz))).mul
        ((continuous_cellHat1D k p.1 z₀ Δz).mul continuous_const))
    exact intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hcBz.intervalIntegrable _ _)
  have hA : ∑ k, ∑ l, A k l =
      (-u p.1.1 (p.2.1 + 2) + 2 * u (p.1.1 + 1) (p.2.1 + 2) - u (p.1.1 + 2) (p.2.1 + 2)) / 6 +
        4 * (-u p.1.1 (p.2.1 + 1) + 2 * u (p.1.1 + 1) (p.2.1 + 1) - u (p.1.1 + 2) (p.2.1 + 1)) / 6 +
        (-u p.1.1 p.2.1 + 2 * u (p.1.1 + 1) p.2.1 - u (p.1.1 + 2) p.2.1) / 6 := by
    rw [sum_sum_q1_quad p.1 p.2 A fun k l hc ↦ by
      dsimp only [A]; rcases hc with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
      · simp [cellHatDeriv1D_eq_zero_of_ne hk1 hk2]
      · simp [cellHat1D_eq_zero_of_ne hl1 hl2]]
    have hcell : ∀ k l : Fin (m + 1), A k l =
        Δz * cellHatDeriv1D k p.1 Δz *
          ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
            q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y * cellHat1D l p.2 y₀ Δz y := fun k l ↦ by
      dsimp only [A]
      have h1 : (∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
          q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y *
            (cellHatDeriv1D k p.1 Δz * cellHat1D l p.2 y₀ Δz y)) =
          cellHatDeriv1D k p.1 Δz *
            ∫ y in gridNode1D y₀ Δz l.1..gridNode1D y₀ Δz (l.1 + 1),
              q1CellInterpDz2D u k.1 l.1 y₀ Δz Δz y * cellHat1D l p.2 y₀ Δz y := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self, h1]; ring
    rw [hcell, hcell, hcell, hcell]
    simp only [cellHatDeriv1D_def, Fin.val_castSucc, Fin.val_succ, ite_true,
      show p.1.1 ≠ p.1.1 + 1 by omega, ite_false, cell_z_val_left, cell_z_val_right,
      mul_neg, mul_inv_cancel₀ hΔz]
    obtain ⟨hL0, hR0⟩ := integral_q1CellInterpDz2D_hat_pair y₀ hΔz u p.1.1 p.2.1
    obtain ⟨hL1, hR1⟩ := integral_q1CellInterpDz2D_hat_pair y₀ hΔz u (p.1.1 + 1) p.2.1
    simp_rw [show p.1.1 + 1 + 1 = p.1.1 + 2 by omega] at hL1 hR1
    rw [hL0, hR0, hL1, hR1]; ring
  rw [hsplit, hA, weakStiffY2D_eq_stencil m z₀ y₀ hΔz, stencilS1Real_def, stencilS3Real_def]; ring

private lemma weakConvZ2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakConvZ2D m z₀ y₀ Δz u p = (Δz / 12) * stencilQ2Real u p.1.1 p.2.1 := by
  rw [weakConvZ2D, sum_sum_q1_hat_prod z₀ y₀ Δz p (fun k l _ y ↦ q1CellInterpDz2D u k l y₀ Δz Δz y)]
  have hcell : ∀ (k l : ℕ) (fz gy : ℝ → ℝ),
      (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
        ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
          q1CellInterpDz2D u k l y₀ Δz Δz y * (fz z * gy y)) =
      (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), fz z) *
        ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
          q1CellInterpDz2D u k l y₀ Δz Δz y * gy y := fun k l fz gy ↦ by
    have h1 : ∀ z, (∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
        q1CellInterpDz2D u k l y₀ Δz Δz y * (fz z * gy y)) =
        fz z * ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
          q1CellInterpDz2D u k l y₀ Δz Δz y * gy y := fun z ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    simp_rw [h1, intervalIntegral.integral_mul_const]
  rw [hcell, hcell, hcell, hcell, integral_rightHat1D_loc _ _ hΔz,
    integral_leftHat1D_loc _ _ hΔz]
  obtain ⟨hL0, hR0⟩ := integral_q1CellInterpDz2D_hat_pair y₀ hΔz u p.1.1 p.2.1
  obtain ⟨hL1, hR1⟩ := integral_q1CellInterpDz2D_hat_pair y₀ hΔz u (p.1.1 + 1) p.2.1
  simp_rw [show p.1.1 + 1 + 1 = p.1.1 + 2 by omega] at hL1 hR1
  rw [hL0, hR0, hL1, hR1, stencilQ2Real_def]; ring

private lemma weakConvY2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakConvY2D m z₀ y₀ Δz u p = (Δz / 12) * stencilQ1Real u p.1.1 p.2.1 := by
  rw [weakConvY2D, sum_sum_q1_hat_prod z₀ y₀ Δz p (fun k l z _ ↦ q1CellInterpDy2D u k l z₀ Δz Δz z)]
  have hcell : ∀ (k l : ℕ) (fz gy : ℝ → ℝ),
      (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
        ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
          q1CellInterpDy2D u k l z₀ Δz Δz z * (fz z * gy y)) =
      (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
          q1CellInterpDy2D u k l z₀ Δz Δz z * fz z) *
        ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1), gy y := fun k l fz gy ↦ by
    have h1 : ∀ z, (∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
        q1CellInterpDy2D u k l z₀ Δz Δz z * (fz z * gy y)) =
        (q1CellInterpDy2D u k l z₀ Δz Δz z * fz z) *
          ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1), gy y := fun _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    simp_rw [h1, intervalIntegral.integral_mul_const]
  rw [hcell, hcell, hcell, hcell]
  simp_rw [integral_rightHat1D_loc _ _ hΔz, integral_leftHat1D_loc _ _ hΔz]
  obtain ⟨hL0, hR0⟩ := integral_q1CellInterpDy2D_hat_pair z₀ hΔz u p.1.1 p.2.1
  obtain ⟨hL1, hR1⟩ := integral_q1CellInterpDy2D_hat_pair z₀ hΔz u p.1.1 (p.2.1 + 1)
  simp_rw [show p.2.1 + 1 + 1 = p.2.1 + 2 by omega] at hL1 hR1
  rw [hL0, hR0, hL1, hR1, stencilQ1Real_def]; ring

private lemma weakMixedYZ2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakMixedYZ2D m z₀ y₀ Δz u p = (1 / 4 : ℝ) * stencilS2Real u p.1.1 p.2.1 := by
  rw [weakMixedYZ2D, sum_sum_q1_hat_prod z₀ y₀ Δz p (fun k l _ _ ↦ q1CellInterpDyz2D u k l Δz Δz)]
  have hcell : ∀ (k l : ℕ) (fz gy : ℝ → ℝ),
      (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
        ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
          q1CellInterpDyz2D u k l Δz Δz * (fz z * gy y)) =
      q1CellInterpDyz2D u k l Δz Δz *
        ((∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), fz z) *
          ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1), gy y) := fun k l fz gy ↦ by
    have h1 : ∀ z, (∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
        q1CellInterpDyz2D u k l Δz Δz * (fz z * gy y)) =
        (q1CellInterpDyz2D u k l Δz Δz * fz z) *
          ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1), gy y := fun _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    simp_rw [h1, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring
  rw [hcell, hcell, hcell, hcell]
  simp_rw [integral_rightHat1D_loc _ _ hΔz, integral_leftHat1D_loc _ _ hΔz]
  simp only [q1CellInterpDyz2D_def, stencilS2Real_def]
  field_simp [hΔz]; ring

private lemma weakMass2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakMass2D m z₀ y₀ Δz B p = (Δz ^ 2 / 36) * stencilM1Real B p.1.1 p.2.1 := by
  rw [weakMass2D,
    sum_sum_q1_hat_prod z₀ y₀ Δz p (fun k l z y ↦ q1CellInterp2D B k l z₀ y₀ Δz Δz z y)]
  have i1 := integral_q1CellInterp2D_sep B p.1.1 p.2.1 z₀ y₀ hΔz hΔz 0 1 0 1
  have i2 := integral_q1CellInterp2D_sep B (p.1.1 + 1) p.2.1 z₀ y₀ hΔz hΔz 1 0 0 1
  have i3 := integral_q1CellInterp2D_sep B p.1.1 (p.2.1 + 1) z₀ y₀ hΔz hΔz 0 1 1 0
  have i4 := integral_q1CellInterp2D_sep B (p.1.1 + 1) (p.2.1 + 1) z₀ y₀ hΔz hΔz 1 0 1 0
  simp only [zero_mul, one_mul, zero_add, add_zero] at i1 i2 i3 i4
  simp_rw [show p.1.1 + 1 + 1 = p.1.1 + 2 by omega] at i2 i4
  simp_rw [show p.2.1 + 1 + 1 = p.2.1 + 2 by omega] at i3 i4
  rw [i1, i2, i3, i4, stencilM1Real_def]; ring

private lemma weakAvgIBPY2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakAvgIBPY2D m z₀ y₀ Δz B p = (Δz / 8) * stencilR1Real B p.1.1 p.2.1 := by
  rw [weakAvgIBPY2D, sum_sum_q1_hat_derivY z₀ y₀ hΔz p (fun k l _ ↦ elementalAvg2D B k l)]
  simp_rw [intervalIntegral.integral_const_mul, integral_rightHat1D_loc _ _ hΔz,
    integral_leftHat1D_loc _ _ hΔz, elementalAvg2D_apply,
    show p.1.1 + 1 + 1 = p.1.1 + 2 by omega, show p.2.1 + 1 + 1 = p.2.1 + 2 by omega,
    stencilR1Real_def]
  ring

private lemma weakAvgMass2D_eq_stencil (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (B : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    weakAvgMass2D m z₀ y₀ Δz B p = (Δz ^ 2 / 16) * stencilN1Real B p.1.1 p.2.1 := by
  rw [weakAvgMass2D, sum_sum_q1_hat_prod z₀ y₀ Δz p (fun k l _ _ ↦ elementalAvg2D B k l)]
  have hcell : ∀ (k l : ℕ) (fz gy : ℝ → ℝ),
      (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
        ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
          elementalAvg2D B k l * (fz z * gy y)) =
      elementalAvg2D B k l *
        (∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), fz z) *
        (∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1), gy y) := fun k l fz gy ↦ by
    have h1 : ∀ z, (∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1),
        elementalAvg2D B k l * (fz z * gy y)) =
        (elementalAvg2D B k l * fz z) *
          ∫ y in gridNode1D y₀ Δz l..gridNode1D y₀ Δz (l + 1), gy y := fun z ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    simp_rw [h1, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [hcell, hcell, hcell, hcell]
  simp_rw [integral_rightHat1D_loc _ _ hΔz, integral_leftHat1D_loc _ _ hΔz]
  simp only [elementalAvg2D_apply, show p.1.1 + 1 + 1 = p.1.1 + 2 by omega,
    show p.2.1 + 1 + 1 = p.2.1 + 2 by omega, stencilN1Real_def]
  ring

private lemma sum_tridiag_mul_ext {m : ℕ} (d o : ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 0)
    (hgm : g (m + 1) = 0) (i : Fin m) :
    (∑ j : Fin m,
        (if i.1 = j.1 then d else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then o else 0) *
          g (j.1 + 1)) =
      o * g i.1 + d * g (i.1 + 1) + o * g (i.1 + 2) := by
  have hterm : ∀ j : Fin m,
      (if i.1 = j.1 then d else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then o else 0) * g (j.1 + 1) =
        (if j.1 + 1 = i.1 then o * g (j.1 + 1) else 0) +
          (if j.1 = i.1 then d * g (j.1 + 1) else 0) +
          (if i.1 + 1 = j.1 then o * g (j.1 + 1) else 0) := fun j ↦ by
    by_cases h0 : i.1 = j.1
    · simp [h0.symm]
    · by_cases h1 : i.1 + 1 = j.1
      · have h2 : j.1 + 1 ≠ i.1 := by omega
        simp [h0, h1, h2, show j.1 ≠ i.1 from fun e ↦ h0 e.symm]
      · by_cases h2 : j.1 + 1 = i.1
        · simp [h0, h1, h2, show j.1 ≠ i.1 from fun e ↦ h0 e.symm]
        · simp [h0, h1, h2, show j.1 ≠ i.1 from fun e ↦ h0 e.symm]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have sLeft : ∑ j : Fin m, (if j.1 + 1 = i.1 then o * g (j.1 + 1) else 0) = o * g i.1 := by
    by_cases hi : 1 ≤ i.1
    · let jl : Fin m := ⟨i.1 - 1, by omega⟩
      have hjl : jl.1 + 1 = i.1 := by dsimp only [jl]; omega
      rw [Finset.sum_eq_single_of_mem jl (Finset.mem_univ _) fun j _ hj ↦ by
        simp [show j.1 + 1 ≠ i.1 from fun e ↦ hj (Fin.ext (by dsimp only [jl]; omega))],
        ite_eq_left_iff.mpr fun h ↦ absurd hjl h, hjl]
    · have hi0 : i.1 = 0 := by omega
      rw [hi0, hg0, mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
  have sMid : ∑ j : Fin m, (if j.1 = i.1 then d * g (j.1 + 1) else 0) = d * g (i.1 + 1) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj ↦ by
      simp [show j.1 ≠ i.1 from fun e ↦ hj (Fin.ext e)]]
    simp
  have sRight : ∑ j : Fin m, (if i.1 + 1 = j.1 then o * g (j.1 + 1) else 0) = o * g (i.1 + 2) := by
    by_cases hi : i.1 + 1 < m
    · let jr : Fin m := ⟨i.1 + 1, hi⟩
      have hjr : i.1 + 1 = jr.1 := rfl
      rw [Finset.sum_eq_single_of_mem jr (Finset.mem_univ _) fun j _ hj ↦ by
        simp [show i.1 + 1 ≠ j.1 from fun e ↦ hj (Fin.ext (by dsimp only [jr]; omega))],
        ite_eq_left_iff.mpr fun h ↦ absurd hjr h]
    · have him : i.1 + 2 = m + 1 := by omega
      rw [him, hgm, mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : i.1 + 1 ≠ j.1 := by omega
        simp [hne]
  rw [sLeft, sMid, sRight]

private lemma sum_kron_tridiag_extNodal2D {m : ℕ} (d₁ o₁ d₂ o₂ : ℝ)
    (u_int : Fin m × Fin m → ℝ) (p : Fin m × Fin m) :
    (∑ q : Fin m × Fin m,
        (if p.1.1 = q.1.1 then d₁ else if p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 then o₁ else 0) *
          (if p.2.1 = q.2.1 then d₂ else if p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 then o₂ else 0) *
          u_int q) =
      o₁ * (o₂ * extNodal2D u_int p.1.1 p.2.1 + d₂ * extNodal2D u_int p.1.1 (p.2.1 + 1) +
          o₂ * extNodal2D u_int p.1.1 (p.2.1 + 2)) +
        d₁ * (o₂ * extNodal2D u_int (p.1.1 + 1) p.2.1 +
          d₂ * extNodal2D u_int (p.1.1 + 1) (p.2.1 + 1) +
          o₂ * extNodal2D u_int (p.1.1 + 1) (p.2.1 + 2)) +
        o₁ * (o₂ * extNodal2D u_int (p.1.1 + 2) p.2.1 +
          d₂ * extNodal2D u_int (p.1.1 + 2) (p.2.1 + 1) +
          o₂ * extNodal2D u_int (p.1.1 + 2) (p.2.1 + 2)) := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin m,
      (∑ j : Fin m,
        (if p.1.1 = i.1 then d₁ else if p.1.1 + 1 = i.1 ∨ i.1 + 1 = p.1.1 then o₁ else 0) *
          (if p.2.1 = j.1 then d₂ else if p.2.1 + 1 = j.1 ∨ j.1 + 1 = p.2.1 then o₂ else 0) *
          u_int (i, j)) =
      (if p.1.1 = i.1 then d₁ else if p.1.1 + 1 = i.1 ∨ i.1 + 1 = p.1.1 then o₁ else 0) *
        (o₂ * extNodal2D u_int (i.1 + 1) p.2.1 + d₂ * extNodal2D u_int (i.1 + 1) (p.2.1 + 1) +
          o₂ * extNodal2D u_int (i.1 + 1) (p.2.1 + 2)) := fun i ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simpa only [extNodal2D_succ_node] using
      sum_tridiag_mul_ext d₂ o₂ (extNodal2D u_int (i.1 + 1)) (extNodal2D_zero_right u_int _)
        (extNodal2D_add_one_right u_int _) p.2
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
  exact sum_tridiag_mul_ext d₁ o₁
    (fun k ↦ o₂ * extNodal2D u_int k p.2.1 + d₂ * extNodal2D u_int k (p.2.1 + 1) +
      o₂ * extNodal2D u_int k (p.2.1 + 2))
    (by simp) (by simp) p.1

/-- Exact 2D `Q_1` weak-form equivalence for the `z`-component vector-potential equation:
assembling `μ σ ∫∫ (∂_z ϕ) v + ∫∫ ∇A_z · ∇v` on square cells of side `Δz` gives
`(Pe / (6 u_z)) [Q2] ϕ - (1 / 3) [S1] A_z`. -/
theorem weakForm2DAz_eq (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (hu : u_z ≠ 0) (ϕ A_z : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    μ * σ * weakConvZ2D m z₀ y₀ Δz ϕ p + weakStiff2D m z₀ y₀ Δz A_z p =
      (Pe / (6 * u_z)) * stencilQ2Real ϕ p.1.1 p.2.1 -
        (1 / 3 : ℝ) * stencilS1Real A_z p.1.1 p.2.1 := by
  intro Pe
  rw [weakConvZ2D_eq_stencil m z₀ y₀ hΔz, weakStiff2D_eq_stencil m z₀ y₀ hΔz]
  dsimp only [Pe]; rw [pecletNumber_def]; field_simp [hu]; ring

/-- Exact 2D `Q_1` weak-form equivalence for the Galerkin scalar-potential equation:
assembling `-∫∫ ∇ϕ · ∇v + u_z ∫∫ (∂_{yz} A_y) v + u_z ∫∫ (∂_y A_z)(∂_y v)` and
`u_z ∫∫ (∂_y B_x) v` gives
`(1/3)[S1] ϕ + (u_z/4)[S2] A_y - (u_z/6)[S3] A_z` and `(u_z Δz / 12)[Q1] B_x`. -/
theorem weakForm2DPhi_galerkin_eq (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u_z : ℝ) (ϕ A_y A_z B_x : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    (-weakStiff2D m z₀ y₀ Δz ϕ p + u_z * weakMixedYZ2D m z₀ y₀ Δz A_y p +
        u_z * weakStiffY2D m z₀ y₀ Δz A_z p =
      (1 / 3 : ℝ) * stencilS1Real ϕ p.1.1 p.2.1 +
        (u_z / 4) * stencilS2Real A_y p.1.1 p.2.1 -
        (u_z / 6) * stencilS3Real A_z p.1.1 p.2.1) ∧
    (u_z * weakConvY2D m z₀ y₀ Δz B_x p =
      (u_z * Δz / 12) * stencilQ1Real B_x p.1.1 p.2.1) := by
  rw [weakStiff2D_eq_stencil m z₀ y₀ hΔz, weakMixedYZ2D_eq_stencil m z₀ y₀ hΔz,
    weakStiffY2D_eq_stencil m z₀ y₀ hΔz, weakConvY2D_eq_stencil m z₀ y₀ hΔz]
  exact ⟨by ring, by ring⟩

/-- Exact 2D `Q_1` weak-form equivalence for the proposed scalar-potential RHS:
integrating the elemental-average input `-u_z ∑ ∬ B_{e1} ∂_y φ_p` yields
`(u_z Δz / 8)[R1] B_x`. -/
theorem weakForm2DPhi_proposed_eq (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u_z : ℝ) (B_x : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    u_z * weakAvgIBPY2D m z₀ y₀ Δz B_x p =
      (u_z * Δz / 8) * stencilR1Real B_x p.1.1 p.2.1 := by
  rw [weakAvgIBPY2D_eq_stencil m z₀ y₀ hΔz]; ring

/-- Exact 2D `Q_1` weak-form equivalence for the Galerkin `y`-component equation:
assembling `μ σ ∫∫ (∂_y ϕ) v + ∫∫ ∇A_y · ∇v + μ σ u_z ∫∫ (∂_z A_y) v - μ σ u_z ∫∫ (∂_y A_z) v`
and `μ σ u_z ∫∫ B_x v` gives
`(Pe/(6 u_z))[Q1] ϕ + (-1/3 [S1] + Pe/6 [Q2]) A_y - (Pe/6)[Q1] A_z` and `(Pe Δz / 18)[M1] B_x`. -/
theorem weakForm2DAy_galerkin_eq (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (hu : u_z ≠ 0) (ϕ A_y A_z B_x : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    (μ * σ * weakConvY2D m z₀ y₀ Δz ϕ p + weakStiff2D m z₀ y₀ Δz A_y p +
        μ * σ * u_z * weakConvZ2D m z₀ y₀ Δz A_y p -
        μ * σ * u_z * weakConvY2D m z₀ y₀ Δz A_z p =
      (Pe / (6 * u_z)) * stencilQ1Real ϕ p.1.1 p.2.1 +
        (-(1 / 3 : ℝ) * stencilS1Real A_y p.1.1 p.2.1 + (Pe / 6) * stencilQ2Real A_y p.1.1 p.2.1) -
        (Pe / 6) * stencilQ1Real A_z p.1.1 p.2.1) ∧
    (μ * σ * u_z * weakMass2D m z₀ y₀ Δz B_x p =
      (Pe * Δz / 18) * stencilM1Real B_x p.1.1 p.2.1) := by
  intro Pe
  simp only [weakConvY2D_eq_stencil m z₀ y₀ hΔz, weakStiff2D_eq_stencil m z₀ y₀ hΔz,
    weakConvZ2D_eq_stencil m z₀ y₀ hΔz, weakMass2D_eq_stencil m z₀ y₀ hΔz]
  dsimp only [Pe]; rw [pecletNumber_def]
  constructor
  · field_simp [hu, hΔz]; ring
  · field_simp [hΔz]; ring

/-- Exact 2D `Q_1` weak-form equivalence for the proposed `y`-component RHS:
assembling `μ σ u_z ∑ ∬ B_{e1} φ_p` gives `(Pe Δz / 8)[N1] B_x`. -/
theorem weakForm2DAy_proposed_eq (m : ℕ) (z₀ y₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (B_x : ℕ → ℕ → ℝ) (p : Fin m × Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    μ * σ * u_z * weakAvgMass2D m z₀ y₀ Δz B_x p =
      (Pe * Δz / 8) * stencilN1Real B_x p.1.1 p.2.1 := by
  intro Pe
  rw [weakAvgMass2D_eq_stencil m z₀ y₀ hΔz]; dsimp only [Pe]; rw [pecletNumber_def]
  field_simp [hΔz]; ring

private lemma sum_kron_scale {m : ℕ} (s₁ s₂ : ℝ) (f g : Fin m × Fin m → ℝ)
    (u_int : Fin m × Fin m → ℝ) :
    (∑ q : Fin m × Fin m, (s₁ * f q) * (s₂ * g q) * u_int q) =
      (s₁ * s₂) * ∑ q : Fin m × Fin m, f q * g q * u_int q := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Matrix-Kronecker equivalence for `q1Stiffness2D` and `q1Mass2D` (`BilinearQ1.Basic`) on
interior 2D nodal vectors `u_int : Fin m × Fin m → ℝ`. -/
theorem weakStiff2D_and_weakMass2D_eq_matrix (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (u_int : Fin m × Fin m → ℝ) (p : Fin m × Fin m) :
    weakStiff2D m z₀ z₀ Δz (extNodal2D u_int) p = (q1Stiffness2D m Δz *ᵥ u_int) p ∧
    weakMass2D m z₀ z₀ Δz (extNodal2D u_int) p = (q1Mass2D m Δz *ᵥ u_int) p := by
  constructor
  · rw [weakStiff2D_eq_stencil m z₀ z₀ hΔz, stencilS1Real_def]
    simp only [mulVec, dotProduct, q1Stiffness2D_apply, p1Stiffness1D_apply, p1Mass1D_apply,
      poissonTridiag_apply, massTridiag_apply, add_mul]
    rw [Finset.sum_add_distrib, sum_kron_scale, sum_kron_scale,
      sum_kron_tridiag_extNodal2D 2 (-1) 4 1, sum_kron_tridiag_extNodal2D 4 1 2 (-1)]
    field_simp [hΔz]; ring
  · rw [weakMass2D_eq_stencil m z₀ z₀ hΔz, stencilM1Real_def]
    simp only [mulVec, dotProduct, q1Mass2D_apply, p1Mass1D_apply, massTridiag_apply]
    rw [sum_kron_scale, sum_kron_tridiag_extNodal2D 4 1 4 1]; ring

end WeakForm2D

end Papers.arxiv_1608_01185
