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

public import PaperLib.Analysis.ZTransform.Separable
public import Papers.arxiv_1608_01185.GoverningEquations
public import Papers.arxiv_1608_01185.Scheme2D

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three-Dimensional Graded Brick Elements, 8-Node Flux Averaging, and 3D Z-Transform Stencils

Formalization of the 3D brick-element extension and graded layer-wise meshing remarks in
Subramanian–Kumar (`arXiv:1608.01185v2`, Section 1 lines 52–53, Section 2.4 Eq. (39) lines 357–364,
and Section 2.5 line 390):

1. **Graded layer-wise grid nodes and variable-width `P_1` cell hats (`lines 52–53, 390`)**:
   cumulative grid coordinates `Papers.arxiv_1608_01185.cumulGridNode`, variable-width hats
   `Papers.arxiv_1608_01185.leftHatVar1D`, `Papers.arxiv_1608_01185.rightHatVar1D`, global
   interior hats `Papers.arxiv_1608_01185.cellHatVar1D`, exact specialization to uniform
   `gridNode1D` and `hat1D`, and 3D zero-boundary interior extension
   `Papers.arxiv_1608_01185.extNodal3D`.
2. **8-node brick elemental flux averaging (Eq. (39)), trilinear `Q_1` interpolant, and
   flux conservation**:
   scalar average `Papers.arxiv_1608_01185.elementalAvg3D`, vector average
   `Papers.arxiv_1608_01185.elementalAvgVec3D`, trilinear cell interpolant
   `Papers.arxiv_1608_01185.q1CellInterp3D`, exact graded cell flux conservation
   `Papers.arxiv_1608_01185.fluxConservation_q1Cell3D`, graded 3D weak-form mass RHS
   `Papers.arxiv_1608_01185.weakAvgMass3DVar`, and specialization to the uniform
   27-point `(1, 2, 1)³ / 64` brick stencil `Papers.arxiv_1608_01185.stencilN3DReal`.
3. **3D bilateral Z-transform, separable 3D stencils, and `(Z_1 + 1)² (Z_2 + 1)² (Z_3 + 1)²`**:
   `Papers.arxiv_1608_01185.zTransform3D`, `Papers.arxiv_1608_01185.stencilApply3D`,
   `Papers.arxiv_1608_01185.stencilSymbol3D`, `Papers.arxiv_1608_01185.outerStencil3D`, 3D
   finite-stencil convolution theorem, double-`-1` zero factorization
   `Papers.arxiv_1608_01185.mul_stencilSymbol3D_n3D`, and a concrete nontrivial graded/uniform 3D
   witness.

## Main declarations

* `Papers.arxiv_1608_01185.cumulGridNode`, `Papers.arxiv_1608_01185.cumulGridNode_const`,
  `Papers.arxiv_1608_01185.strictMono_cumulGridNode`, `Papers.arxiv_1608_01185.leftHatVar1D`,
  `Papers.arxiv_1608_01185.rightHatVar1D`, `Papers.arxiv_1608_01185.cellHatVar1D`,
  `Papers.arxiv_1608_01185.extNodal3D`.
* `Papers.arxiv_1608_01185.elementalAvg3D`, `Papers.arxiv_1608_01185.elementalAvgVec3D`,
  `Papers.arxiv_1608_01185.q1CellInterp3D`, `Papers.arxiv_1608_01185.q1CellInterp3D_extNodal3D`,
  `Papers.arxiv_1608_01185.fluxConservation_q1Cell3D`, `Papers.arxiv_1608_01185.stencilN3DReal`,
  `Papers.arxiv_1608_01185.weakAvgMass3DVar`,
  `Papers.arxiv_1608_01185.weakAvgMass3DVar_eq_weightedSum`,
  `Papers.arxiv_1608_01185.weakAvgMass3D_eq_stencil`.
* `Papers.arxiv_1608_01185.zTransform3D`, `Papers.arxiv_1608_01185.zTransform3DSummable`,
  `Papers.arxiv_1608_01185.stencilApply3D`, `Papers.arxiv_1608_01185.stencilSymbol3D`,
  `Papers.arxiv_1608_01185.outerStencil3D`,
  `Papers.arxiv_1608_01185.zTransform3D_stencilApply3D`,
  `Papers.arxiv_1608_01185.stencilSymbol3D_outerStencil3D`,
  `Papers.arxiv_1608_01185.n3DStencil3D`,
  `Papers.arxiv_1608_01185.mul_stencilSymbol3D_n3D`, `Papers.arxiv_1608_01185.liftNat3D`,
  `Papers.arxiv_1608_01185.stencilApply3D_n3D_liftNat3D`,
  `Papers.arxiv_1608_01185.fem3D_assembly_concrete_witness`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`):
* Section 1 (lines 52–53) and Section 2.5 (line 390): graded layer-wise regular grids
  (`Papers.arxiv_1608_01185.cumulGridNode`, `Papers.arxiv_1608_01185.weakAvgMass3DVar`).
* Section 2.4 (Eq. (39), lines 357–364): 8-node brick element flux averaging
  `Papers.arxiv_1608_01185.elementalAvgVec3D` and `Papers.arxiv_1608_01185.elementalAvg3D`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

open Complex Filter Matrix MeasureTheory Topology
open scoped intervalIntegral

/-! ### 1. Graded Layer-Wise 1D Grid Nodes, Variable Hats, and 3D Zero-Boundary Extension -/

section GradedGrid3D

/-- Cumulative node coordinate `x₀ + ∑_{j < k} Δ j` along a graded layer-wise grid with layer
widths `Δ : ℕ → ℝ`. -/
def cumulGridNode (x₀ : ℝ) (Δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => cumulGridNode x₀ Δ k + Δ k

theorem cumulGridNode_def (x₀ : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    cumulGridNode x₀ Δ k = match k with
      | 0 => x₀
      | j + 1 => cumulGridNode x₀ Δ j + Δ j := by
  cases k <;> rfl

@[simp, grind =]
theorem cumulGridNode_zero (x₀ : ℝ) (Δ : ℕ → ℝ) : cumulGridNode x₀ Δ 0 = x₀ := rfl

@[simp, grind =]
theorem cumulGridNode_succ (x₀ : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    cumulGridNode x₀ Δ (k + 1) = cumulGridNode x₀ Δ k + Δ k := rfl

/-- Width of cell `k` on a cumulative graded grid equals `Δ k`. -/
theorem cumulGridNode_sub_self (x₀ : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    cumulGridNode x₀ Δ (k + 1) - cumulGridNode x₀ Δ k = Δ k := by
  rw [cumulGridNode_succ, add_sub_cancel_left]

/-- On uniform layer width `Δ = fun _ ↦ h`, `cumulGridNode x₀ (fun _ ↦ h) k` coincides with
`Matrix.gridNode1D x₀ h k`. -/
theorem cumulGridNode_const (x₀ h : ℝ) (k : ℕ) :
    cumulGridNode x₀ (fun _ ↦ h) k = gridNode1D x₀ h k := by
  induction k with
  | zero => simp [gridNode1D_def]
  | succ k ih =>
    rw [cumulGridNode_succ, ih, gridNode1D_succ]

/-- Strictly positive layer widths `∀ k, 0 < Δ k` yield a strictly increasing grid. -/
theorem strictMono_cumulGridNode {x₀ : ℝ} {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 < Δ k) :
    StrictMono (cumulGridNode x₀ Δ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [cumulGridNode_succ]
    linarith [hΔ k]

/-- Left variable-width `P_1` cell hat `(x_{k+1} - x) / Δ k` on `[x_k, x_{k+1}]`. -/
noncomputable def leftHatVar1D (k : ℕ) (x₀ : ℝ) (Δ : ℕ → ℝ) (x : ℝ) : ℝ :=
  (cumulGridNode x₀ Δ (k + 1) - x) / Δ k

theorem leftHatVar1D_def (k : ℕ) (x₀ : ℝ) (Δ : ℕ → ℝ) (x : ℝ) :
    leftHatVar1D k x₀ Δ x = (cumulGridNode x₀ Δ (k + 1) - x) / Δ k := rfl

/-- Right variable-width `P_1` cell hat `(x - x_k) / Δ k` on `[x_k, x_{k+1}]`. -/
noncomputable def rightHatVar1D (k : ℕ) (x₀ : ℝ) (Δ : ℕ → ℝ) (x : ℝ) : ℝ :=
  (x - cumulGridNode x₀ Δ k) / Δ k

theorem rightHatVar1D_def (k : ℕ) (x₀ : ℝ) (Δ : ℕ → ℝ) (x : ℝ) :
    rightHatVar1D k x₀ Δ x = (x - cumulGridNode x₀ Δ k) / Δ k := rfl

/-- On uniform width `fun _ ↦ h`, `leftHatVar1D` equals `leftHat1D`. -/
theorem leftHatVar1D_const (k : ℕ) (x₀ h x : ℝ) :
    leftHatVar1D k x₀ (fun _ ↦ h) x = leftHat1D k x₀ h x := by
  rw [leftHatVar1D_def, leftHat1D_def, cumulGridNode_const]

/-- On uniform width `fun _ ↦ h`, `rightHatVar1D` equals `rightHat1D`. -/
theorem rightHatVar1D_const (k : ℕ) (x₀ h x : ℝ) :
    rightHatVar1D k x₀ (fun _ ↦ h) x = rightHat1D k x₀ h x := by
  rw [rightHatVar1D_def, rightHat1D_def, cumulGridNode_const]

/-- Partition of unity `leftHatVar1D + rightHatVar1D = 1` on cell `k` when `Δ k ≠ 0`. -/
theorem leftHatVar1D_add_rightHatVar1D {k : ℕ} (x₀ : ℝ) {Δ : ℕ → ℝ} (hΔ : Δ k ≠ 0) (x : ℝ) :
    leftHatVar1D k x₀ Δ x + rightHatVar1D k x₀ Δ x = 1 := by
  rw [leftHatVar1D_def, rightHatVar1D_def, cumulGridNode_succ]
  field_simp [hΔ]; ring

/-- Restriction of the `j`-th interior `P_1` hat basis function on a graded grid to cell `k`. -/
noncomputable def cellHatVar1D {m : ℕ} (k : Fin (m + 1)) (j : Fin m) (x₀ : ℝ) (Δ : ℕ → ℝ)
    (x : ℝ) : ℝ :=
  if j.1 = k.1 then rightHatVar1D k.1 x₀ Δ x
  else if j.1 + 1 = k.1 then leftHatVar1D k.1 x₀ Δ x
  else 0

theorem cellHatVar1D_def {m : ℕ} (k : Fin (m + 1)) (j : Fin m) (x₀ : ℝ) (Δ : ℕ → ℝ) (x : ℝ) :
    cellHatVar1D k j x₀ Δ x =
      if j.1 = k.1 then rightHatVar1D k.1 x₀ Δ x
      else if j.1 + 1 = k.1 then leftHatVar1D k.1 x₀ Δ x
      else 0 := rfl

/-- On uniform width `fun _ ↦ h`, `cellHatVar1D` coincides with `Matrix.cellHat1D`. -/
theorem cellHatVar1D_const {m : ℕ} (k : Fin (m + 1)) (j : Fin m) (x₀ h x : ℝ) :
    cellHatVar1D k j x₀ (fun _ ↦ h) x = cellHat1D k j x₀ h x := by
  rw [cellHatVar1D_def, cellHat1D_def, rightHatVar1D_const, leftHatVar1D_const,
    rightHat1D_def, leftHat1D_def]

/-- Vanishing of `cellHatVar1D k j` outside the two cells adjacent to node `j`. -/
theorem cellHatVar1D_eq_zero_of_ne {m : ℕ} {k : Fin (m + 1)} {j : Fin m}
    (h1 : k.1 ≠ j.1) (h2 : k.1 ≠ j.1 + 1) (x₀ : ℝ) (Δ : ℕ → ℝ) (x : ℝ) :
    cellHatVar1D k j x₀ Δ x = 0 := by
  rw [cellHatVar1D_def, ite_eq_right h1.symm, ite_eq_right h2.symm]

/-- Zero-boundary extension of an interior 3D nodal vector `u : Fin m × Fin m × Fin m → ℝ` to
`ℕ → ℕ → ℕ → ℝ`. -/
def extNodal3D {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (i j l : ℕ) : ℝ :=
  if h : (1 ≤ i ∧ i ≤ m) ∧ (1 ≤ j ∧ j ≤ m) ∧ (1 ≤ l ∧ l ≤ m) then
    u (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩, ⟨l - 1, by omega⟩)
  else 0

theorem extNodal3D_def {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (i j l : ℕ) :
    extNodal3D u i j l =
      if h : (1 ≤ i ∧ i ≤ m) ∧ (1 ≤ j ∧ j ≤ m) ∧ (1 ≤ l ∧ l ≤ m) then
        u (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩, ⟨l - 1, by omega⟩)
      else 0 := rfl

@[simp, grind =]
theorem extNodal3D_zero_fst {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (j l : ℕ) :
    extNodal3D u 0 j l = 0 := by simp [extNodal3D_def]

@[simp, grind =]
theorem extNodal3D_zero_snd {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (i l : ℕ) :
    extNodal3D u i 0 l = 0 := by simp [extNodal3D_def]

@[simp, grind =]
theorem extNodal3D_zero_thd {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (i j : ℕ) :
    extNodal3D u i j 0 = 0 := by simp [extNodal3D_def]

@[simp, grind =]
theorem extNodal3D_add_one_fst {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (j l : ℕ) :
    extNodal3D u (m + 1) j l = 0 := by simp [extNodal3D_def]

@[simp, grind =]
theorem extNodal3D_add_one_snd {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (i l : ℕ) :
    extNodal3D u i (m + 1) l = 0 := by simp [extNodal3D_def]

@[simp, grind =]
theorem extNodal3D_add_one_thd {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (i j : ℕ) :
    extNodal3D u i j (m + 1) = 0 := by simp [extNodal3D_def]

@[simp, grind =]
theorem extNodal3D_succ_node {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ) (a b c : Fin m) :
    extNodal3D u (a.1 + 1) (b.1 + 1) (c.1 + 1) = u (a, b, c) := by
  rw [extNodal3D_def]; split_ifs with h
  · rfl
  · exact absurd ⟨⟨by omega, a.isLt⟩, ⟨by omega, b.isLt⟩, ⟨by omega, c.isLt⟩⟩ h

end GradedGrid3D

/-! ### 2. 8-Node Brick Flux Averaging, Trilinear `Q_1`, and Stencil -/

section BrickWeakForm3D

/-- Eight-node brick elemental arithmetic average:
`(1 / 8) * ∑_{(a,b,c) ∈ {0,1}³} B(i + a, j + b, l + c)`. -/
noncomputable def elementalAvg3D (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : ℝ :=
  (B i j l + B (i + 1) j l + B i (j + 1) l + B (i + 1) (j + 1) l +
    B i j (l + 1) + B (i + 1) j (l + 1) + B i (j + 1) (l + 1) + B (i + 1) (j + 1) (l + 1)) / 8

theorem elementalAvg3D_def (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) :
    elementalAvg3D B i j l =
      (B i j l + B (i + 1) j l + B i (j + 1) l + B (i + 1) (j + 1) l +
        B i j (l + 1) + B (i + 1) j (l + 1) + B i (j + 1) (l + 1) +
        B (i + 1) (j + 1) (l + 1)) / 8 := rfl

@[simp, grind =]
theorem elementalAvg3D_apply (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) :
    elementalAvg3D B i j l =
      (B i j l + B (i + 1) j l + B i (j + 1) l + B (i + 1) (j + 1) l +
        B i j (l + 1) + B (i + 1) j (l + 1) + B i (j + 1) (l + 1) +
        B (i + 1) (j + 1) (l + 1)) / 8 := rfl

/-- Triple-sum form of `elementalAvg3D` over `{0, 1}³`. -/
theorem elementalAvg3D_eq_sum (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) :
    elementalAvg3D B i j l =
      (1 / 8 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, B (i + a.1) (j + b.1) (l + c.1) := by
  simp only [elementalAvg3D_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  ring

/-- Eight-node brick elemental vector flux average in `Vec3`. -/
noncomputable def elementalAvgVec3D (B : ℕ → ℕ → ℕ → Vec3) (i j l : ℕ) : Vec3 :=
  (1 / 8 : ℝ) • ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, B (i + a.1) (j + b.1) (l + c.1)

theorem elementalAvgVec3D_def (B : ℕ → ℕ → ℕ → Vec3) (i j l : ℕ) :
    elementalAvgVec3D B i j l =
      (1 / 8 : ℝ) • ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, B (i + a.1) (j + b.1) (l + c.1) := rfl

/-- Componentwise identification of `elementalAvgVec3D` with `(B_{xe}, B_{ye}, B_{ze})`. -/
theorem elementalAvgVec3D_apply_coord (B : ℕ → ℕ → ℕ → Vec3) (i j l : ℕ) (coord : Fin 3) :
    elementalAvgVec3D B i j l coord =
      elementalAvg3D (fun a b d ↦ B a b d coord) i j l := by
  rw [elementalAvgVec3D_def, elementalAvg3D_eq_sum]
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply]

/-- Trilinear `Q_1` nodal interpolant on brick cell `(i, j, l)` of a graded grid. -/
noncomputable def q1CellInterp3D (u : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ)
    (x₀ y₀ z₀ : ℝ) (Δx Δy Δz : ℕ → ℝ) (x y z : ℝ) : ℝ :=
  u i j l * (leftHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
    u (i + 1) j l *
      (rightHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
    u i (j + 1) l *
      (leftHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
    u (i + 1) (j + 1) l *
      (rightHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
    u i j (l + 1) *
      (leftHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) +
    u (i + 1) j (l + 1) *
      (rightHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) +
    u i (j + 1) (l + 1) *
      (leftHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) +
    u (i + 1) (j + 1) (l + 1) *
      (rightHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z)

theorem q1CellInterp3D_def (u : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ)
    (x₀ y₀ z₀ : ℝ) (Δx Δy Δz : ℕ → ℝ) (x y z : ℝ) :
    q1CellInterp3D u i j l x₀ y₀ z₀ Δx Δy Δz x y z =
      u i j l * (leftHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
        u (i + 1) j l *
          (rightHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
        u i (j + 1) l *
          (leftHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
        u (i + 1) (j + 1) l *
          (rightHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * leftHatVar1D l z₀ Δz z) +
        u i j (l + 1) *
          (leftHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) +
        u (i + 1) j (l + 1) *
          (rightHatVar1D i x₀ Δx x * leftHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) +
        u i (j + 1) (l + 1) *
          (leftHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) +
        u (i + 1) (j + 1) (l + 1) *
          (rightHatVar1D i x₀ Δx x * rightHatVar1D j y₀ Δy y * rightHatVar1D l z₀ Δz z) := rfl

private lemma continuous_leftHatVar1D (k : ℕ) (x₀ : ℝ) (Δ : ℕ → ℝ) :
    Continuous (leftHatVar1D k x₀ Δ) := by
  rw [show leftHatVar1D k x₀ Δ = fun x ↦ (cumulGridNode x₀ Δ (k + 1) - x) / Δ k from
    funext (leftHatVar1D_def k x₀ Δ)]
  fun_prop

private lemma continuous_rightHatVar1D (k : ℕ) (x₀ : ℝ) (Δ : ℕ → ℝ) :
    Continuous (rightHatVar1D k x₀ Δ) := by
  rw [show rightHatVar1D k x₀ Δ = fun x ↦ (x - cumulGridNode x₀ Δ k) / Δ k from
    funext (rightHatVar1D_def k x₀ Δ)]
  fun_prop

private lemma integral_leftHatVar1D (k : ℕ) (x₀ : ℝ) {Δ : ℕ → ℝ} (hΔ : Δ k ≠ 0) :
    ∫ x in cumulGridNode x₀ Δ k..cumulGridNode x₀ Δ (k + 1), leftHatVar1D k x₀ Δ x = Δ k / 2 := by
  rw [cumulGridNode_succ]
  simp only [leftHatVar1D_def, cumulGridNode_succ]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) _,
    sub_self, add_sub_cancel_left, integral_id]
  field_simp [hΔ]; ring

private lemma integral_rightHatVar1D (k : ℕ) (x₀ : ℝ) {Δ : ℕ → ℝ} (hΔ : Δ k ≠ 0) :
    ∫ x in cumulGridNode x₀ Δ k..cumulGridNode x₀ Δ (k + 1), rightHatVar1D k x₀ Δ x =
      Δ k / 2 := by
  rw [cumulGridNode_succ]
  simp only [rightHatVar1D_def]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) _,
    sub_self, add_sub_cancel_left, integral_id]
  field_simp [hΔ]; ring

private lemma integral_brick_term_prod (c : ℝ) (i j l : ℕ) (x₀ y₀ z₀ : ℝ)
    (Δx Δy Δz : ℕ → ℝ) (fx gy hz : ℝ → ℝ) :
    (∫ x in cumulGridNode x₀ Δx i..cumulGridNode x₀ Δx (i + 1),
      ∫ y in cumulGridNode y₀ Δy j..cumulGridNode y₀ Δy (j + 1),
        ∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1),
          c * (fx x * gy y * hz z)) =
      c * ((∫ x in cumulGridNode x₀ Δx i..cumulGridNode x₀ Δx (i + 1), fx x) *
        (∫ y in cumulGridNode y₀ Δy j..cumulGridNode y₀ Δy (j + 1), gy y) *
        (∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1), hz z)) := by
  have hz_eq : ∀ x y : ℝ,
      (∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1), c * (fx x * gy y * hz z)) =
        (c * fx x * gy y) *
          ∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1), hz z := fun x y ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  simp_rw [hz_eq]
  have hy_eq : ∀ x : ℝ,
      (∫ y in cumulGridNode y₀ Δy j..cumulGridNode y₀ Δy (j + 1),
        (c * fx x * gy y) * ∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1), hz z) =
        (c * fx x * ∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1), hz z) *
          ∫ y in cumulGridNode y₀ Δy j..cumulGridNode y₀ Δy (j + 1), gy y := fun x ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  simp_rw [hy_eq, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  ring

private lemma triple_integral_add {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (f g : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z + g x y z) =
      (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z) +
        (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, g x y z) := by
  have hfz : ∀ x y, IntervalIntegrable (fun z ↦ f x y z) volume a₃ b₃ := fun x y ↦
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
      _ _
  have hgz : ∀ x y, IntervalIntegrable (fun z ↦ g x y z) volume a₃ b₃ := fun x y ↦
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
      _ _
  have hadd_z : ∀ x y, (∫ z in a₃..b₃, f x y z + g x y z) =
      (∫ z in a₃..b₃, f x y z) + (∫ z in a₃..b₃, g x y z) :=
    fun x y ↦ intervalIntegral.integral_add (hfz x y) (hgz x y)
  simp_rw [hadd_z]
  have hf1 : Continuous fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2 :=
    hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hg1 : Continuous fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2 :=
    hg.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hf_yz : Continuous fun q : ℝ × ℝ ↦ ∫ z in a₃..b₃, f q.1 q.2 z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf1 a₃ b₃
  have hg_yz : Continuous fun q : ℝ × ℝ ↦ ∫ z in a₃..b₃, g q.1 q.2 z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg1 a₃ b₃
  have hfy : ∀ x, Continuous fun y ↦ ∫ z in a₃..b₃, f x y z :=
    fun x ↦ hf_yz.comp (continuous_const.prodMk continuous_id)
  have hgy : ∀ x, Continuous fun y ↦ ∫ z in a₃..b₃, g x y z :=
    fun x ↦ hg_yz.comp (continuous_const.prodMk continuous_id)
  have hadd_y : ∀ x, (∫ y in a₂..b₂, (∫ z in a₃..b₃, f x y z) + ∫ z in a₃..b₃, g x y z) =
      (∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z) + (∫ y in a₂..b₂, ∫ z in a₃..b₃, g x y z) :=
    fun x ↦ intervalIntegral.integral_add
      ((hfy x).intervalIntegrable _ _) ((hgy x).intervalIntegrable _ _)
  simp_rw [hadd_y]
  have hx_f : Continuous fun x ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_yz a₂ b₂
  have hx_g : Continuous fun x ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, g x y z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_yz a₂ b₂
  exact intervalIntegral.integral_add (hx_f.intervalIntegrable _ _) (hx_g.intervalIntegrable _ _)

/-- **Total flux conservation on a 3D graded brick cell `(i, j, l)`**:
for any layer widths with `Δx i ≠ 0`, `Δy j ≠ 0`, and `Δz l ≠ 0`, the iterated volume integral of
the trilinear `Q_1` interpolant over brick `(i, j, l)` equals
`Δx i * Δy j * Δz l * elementalAvg3D B i j l`. -/
theorem fluxConservation_q1Cell3D (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) (x₀ y₀ z₀ : ℝ)
    {Δx Δy Δz : ℕ → ℝ} (hx : Δx i ≠ 0) (hy : Δy j ≠ 0) (hz : Δz l ≠ 0) :
    (∫ x in cumulGridNode x₀ Δx i..cumulGridNode x₀ Δx (i + 1),
      ∫ y in cumulGridNode y₀ Δy j..cumulGridNode y₀ Δy (j + 1),
        ∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1),
          q1CellInterp3D B i j l x₀ y₀ z₀ Δx Δy Δz x y z) =
      Δx i * Δy j * Δz l * elementalAvg3D B i j l := by
  have hLx := continuous_leftHatVar1D i x₀ Δx
  have hRx := continuous_rightHatVar1D i x₀ Δx
  have hLy := continuous_leftHatVar1D j y₀ Δy
  have hRy := continuous_rightHatVar1D j y₀ Δy
  have hLz := continuous_leftHatVar1D l z₀ Δz
  have hRz := continuous_rightHatVar1D l z₀ Δz
  let T : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ :=
    fun fx gy hz' c x y z ↦ c * (fx x * gy y * hz' z)
  have hc : ∀ (fx gy hz' : ℝ → ℝ) (c : ℝ),
      Continuous fx → Continuous gy → Continuous hz' →
      Continuous (fun p : ℝ × ℝ × ℝ ↦ T fx gy hz' c p.1 p.2.1 p.2.2) :=
    fun fx gy hz' c h1 h2 h3 ↦ continuous_const.mul
      (((h1.comp continuous_fst).mul (h2.comp (continuous_fst.comp continuous_snd))).mul
        (h3.comp (continuous_snd.comp continuous_snd)))
  let f₀₀₀ := T (leftHatVar1D i x₀ Δx) (leftHatVar1D j y₀ Δy) (leftHatVar1D l z₀ Δz) (B i j l)
  let f₁₀₀ := T (rightHatVar1D i x₀ Δx) (leftHatVar1D j y₀ Δy) (leftHatVar1D l z₀ Δz)
    (B (i + 1) j l)
  let f₀₁₀ := T (leftHatVar1D i x₀ Δx) (rightHatVar1D j y₀ Δy) (leftHatVar1D l z₀ Δz)
    (B i (j + 1) l)
  let f₁₁₀ := T (rightHatVar1D i x₀ Δx) (rightHatVar1D j y₀ Δy) (leftHatVar1D l z₀ Δz)
    (B (i + 1) (j + 1) l)
  let f₀₀₁ := T (leftHatVar1D i x₀ Δx) (leftHatVar1D j y₀ Δy) (rightHatVar1D l z₀ Δz)
    (B i j (l + 1))
  let f₁₀₁ := T (rightHatVar1D i x₀ Δx) (leftHatVar1D j y₀ Δy) (rightHatVar1D l z₀ Δz)
    (B (i + 1) j (l + 1))
  let f₀₁₁ := T (leftHatVar1D i x₀ Δx) (rightHatVar1D j y₀ Δy) (rightHatVar1D l z₀ Δz)
    (B i (j + 1) (l + 1))
  let f₁₁₁ := T (rightHatVar1D i x₀ Δx) (rightHatVar1D j y₀ Δy) (rightHatVar1D l z₀ Δz)
    (B (i + 1) (j + 1) (l + 1))
  have hc₀₀₀ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₀₀₀ p.1 p.2.1 p.2.2) := hc _ _ _ _ hLx hLy hLz
  have hc₁₀₀ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₁₀₀ p.1 p.2.1 p.2.2) := hc _ _ _ _ hRx hLy hLz
  have hc₀₁₀ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₀₁₀ p.1 p.2.1 p.2.2) := hc _ _ _ _ hLx hRy hLz
  have hc₁₁₀ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₁₁₀ p.1 p.2.1 p.2.2) := hc _ _ _ _ hRx hRy hLz
  have hc₀₀₁ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₀₀₁ p.1 p.2.1 p.2.2) := hc _ _ _ _ hLx hLy hRz
  have hc₁₀₁ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₁₀₁ p.1 p.2.1 p.2.2) := hc _ _ _ _ hRx hLy hRz
  have hc₀₁₁ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₀₁₁ p.1 p.2.1 p.2.2) := hc _ _ _ _ hLx hRy hRz
  have hc₁₁₁ : Continuous (fun p : ℝ × ℝ × ℝ ↦ f₁₁₁ p.1 p.2.1 p.2.2) := hc _ _ _ _ hRx hRy hRz
  change (∫ x in cumulGridNode x₀ Δx i..cumulGridNode x₀ Δx (i + 1),
    ∫ y in cumulGridNode y₀ Δy j..cumulGridNode y₀ Δy (j + 1),
      ∫ z in cumulGridNode z₀ Δz l..cumulGridNode z₀ Δz (l + 1),
        ((((((f₀₀₀ x y z + f₁₀₀ x y z) + f₀₁₀ x y z) + f₁₁₀ x y z) + f₀₀₁ x y z) +
          f₁₀₁ x y z) + f₀₁₁ x y z) + f₁₁₁ x y z) = _
  rw [triple_integral_add _ _ (((((hc₀₀₀.add hc₁₀₀).add hc₀₁₀).add hc₁₁₀).add hc₀₀₁).add
      hc₁₀₁ |>.add hc₀₁₁) hc₁₁₁,
    triple_integral_add _ _ ((((hc₀₀₀.add hc₁₀₀).add hc₀₁₀).add hc₁₁₀).add hc₀₀₁ |>.add hc₁₀₁)
      hc₀₁₁,
    triple_integral_add _ _ (((hc₀₀₀.add hc₁₀₀).add hc₀₁₀).add hc₁₁₀ |>.add hc₀₀₁) hc₁₀₁,
    triple_integral_add _ _ ((hc₀₀₀.add hc₁₀₀).add hc₀₁₀ |>.add hc₁₁₀) hc₀₀₁,
    triple_integral_add _ _ ((hc₀₀₀.add hc₁₀₀).add hc₀₁₀) hc₁₁₀,
    triple_integral_add _ _ (hc₀₀₀.add hc₁₀₀) hc₀₁₀,
    triple_integral_add _ _ hc₀₀₀ hc₁₀₀]
  simp only [f₀₀₀, f₁₀₀, f₀₁₀, f₁₁₀, f₀₀₁, f₁₀₁, f₀₁₁, f₁₁₁, T]
  rw [integral_brick_term_prod, integral_brick_term_prod, integral_brick_term_prod,
    integral_brick_term_prod, integral_brick_term_prod, integral_brick_term_prod,
    integral_brick_term_prod, integral_brick_term_prod,
    integral_leftHatVar1D i x₀ hx, integral_rightHatVar1D i x₀ hx,
    integral_leftHatVar1D j y₀ hy, integral_rightHatVar1D j y₀ hy,
    integral_leftHatVar1D l z₀ hz, integral_rightHatVar1D l z₀ hz,
    elementalAvg3D_apply]
  ring

private lemma sum_fin_succ_pair3D {m : ℕ} (i : Fin m) (f : Fin (m + 1) → ℝ)
    (hf : ∀ k : Fin (m + 1), k.1 ≠ i.1 → k.1 ≠ i.1 + 1 → f k = 0) :
    ∑ k : Fin (m + 1), f k = f i.castSucc + f i.succ := by
  have hne : i.castSucc ≠ i.succ := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (m + 1))))]
  · exact Finset.sum_pair hne
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hf k (fun h ↦ hk.1 (Fin.ext (by simp [h]))) (fun h ↦ hk.2 (Fin.ext (by simp [h])))

/-- Expanding an interior trilinear `Q_1` nodal combination on brick `(i, j, l)` agrees with
`q1CellInterp3D (extNodal3D u)`. -/
theorem q1CellInterp3D_extNodal3D {m : ℕ} (u : Fin m × Fin m × Fin m → ℝ)
    (i j l : Fin (m + 1)) (x₀ y₀ z₀ : ℝ) (Δx Δy Δz : ℕ → ℝ) (x y z : ℝ) :
    (∑ p : Fin m × Fin m × Fin m,
        u p * (cellHatVar1D i p.1 x₀ Δx x * cellHatVar1D j p.2.1 y₀ Δy y *
          cellHatVar1D l p.2.2 z₀ Δz z)) =
      q1CellInterp3D (extNodal3D u) i.1 j.1 l.1 x₀ y₀ z₀ Δx Δy Δz x y z := by
  let Fx : Fin m → ℝ := fun a ↦ cellHatVar1D i a x₀ Δx x
  let Fy : Fin m → ℝ := fun b ↦ cellHatVar1D j b y₀ Δy y
  let Fz : Fin m → ℝ := fun c ↦ cellHatVar1D l c z₀ Δz z
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, u (a, b, c) * (Fx a * Fy b * Fz c)) = _
  have h1d : ∀ (k : Fin (m + 1)) (L R : ℝ) (g : ℕ → ℝ) (F : Fin m → ℝ),
      g 0 = 0 → g (m + 1) = 0 →
      (∀ c : Fin m, g (c.1 + 1) * F c =
        g (c.1 + 1) * (if c.1 = k.1 then R else if c.1 + 1 = k.1 then L else 0)) →
      (∑ c : Fin m, g (c.1 + 1) * F c) = g k.1 * L + g (k.1 + 1) * R := by
    intro k L R g F hg0 hgm hF
    rw [Finset.sum_congr rfl fun c _ ↦ hF c]
    have hsep : ∀ c : Fin m,
        g (c.1 + 1) * (if c.1 = k.1 then R else if c.1 + 1 = k.1 then L else 0) =
          (if c.1 = k.1 then g (c.1 + 1) * R else 0) +
            (if c.1 + 1 = k.1 then g (c.1 + 1) * L else 0) := fun c ↦ by
      by_cases hc1 : c.1 = k.1
      · simp [hc1]
      · by_cases hc2 : c.1 + 1 = k.1 <;> simp [hc1, hc2]
    rw [Finset.sum_congr rfl fun c _ ↦ hsep c, Finset.sum_add_distrib]
    have hR : ∑ c : Fin m, (if c.1 = k.1 then g (c.1 + 1) * R else 0) = g (k.1 + 1) * R := by
      by_cases hk : k.1 < m
      · let ck : Fin m := ⟨k.1, hk⟩
        rw [Finset.sum_eq_single_of_mem ck (Finset.mem_univ _) fun c _ hc ↦ by
          simp [show c.1 ≠ k.1 from fun h ↦ hc (Fin.ext h)], ite_eq_left rfl]
      · have hkm : k.1 = m := by omega
        rw [hkm, hgm, zero_mul]
        exact Finset.sum_eq_zero fun c _ ↦ by simp [c.isLt.ne]
    have hL : ∑ c : Fin m, (if c.1 + 1 = k.1 then g (c.1 + 1) * L else 0) = g k.1 * L := by
      by_cases hk : 1 ≤ k.1
      · let ck : Fin m := ⟨k.1 - 1, by omega⟩
        have hck : ck.1 + 1 = k.1 := by dsimp only [ck]; omega
        rw [Finset.sum_eq_single_of_mem ck (Finset.mem_univ _) fun c _ hc ↦ by
          simp [show c.1 + 1 ≠ k.1 from fun h ↦ hc (Fin.ext (by dsimp only [ck]; omega))],
          ite_eq_left hck, hck]
      · have hk0 : k.1 = 0 := by omega
        rw [hk0, hg0, zero_mul]
        exact Finset.sum_eq_zero fun c _ ↦ by simp
    rw [hR, hL, add_comm]
  have hz : ∀ a b : Fin m,
      (∑ c : Fin m, u (a, b, c) * (Fx a * Fy b * Fz c)) =
        (extNodal3D u (a.1 + 1) (b.1 + 1) l.1 * leftHatVar1D l.1 z₀ Δz z +
          extNodal3D u (a.1 + 1) (b.1 + 1) (l.1 + 1) * rightHatVar1D l.1 z₀ Δz z) *
          (Fx a * Fy b) := fun a b ↦ by
    rw [show (∑ c : Fin m, u (a, b, c) * (Fx a * Fy b * Fz c)) =
        (∑ c : Fin m, extNodal3D u (a.1 + 1) (b.1 + 1) (c.1 + 1) * Fz c) * (Fx a * Fy b) by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [extNodal3D_succ_node]; ring]
    congr 1
    exact h1d l (leftHatVar1D l.1 z₀ Δz z) (rightHatVar1D l.1 z₀ Δz z)
      (extNodal3D u (a.1 + 1) (b.1 + 1)) Fz (extNodal3D_zero_thd u _ _)
      (extNodal3D_add_one_thd u _ _) fun c ↦ by simp only [Fz, cellHatVar1D_def]
  simp_rw [hz]
  have hsplit_y : ∀ (a : Fin m) (d : ℕ),
      (∑ b : Fin m, extNodal3D u (a.1 + 1) (b.1 + 1) d * (Fx a * Fy b)) =
        (extNodal3D u (a.1 + 1) j.1 d * leftHatVar1D j.1 y₀ Δy y +
          extNodal3D u (a.1 + 1) (j.1 + 1) d * rightHatVar1D j.1 y₀ Δy y) * Fx a := fun a d ↦ by
    rw [show (∑ b : Fin m, extNodal3D u (a.1 + 1) (b.1 + 1) d * (Fx a * Fy b)) =
        (∑ b : Fin m, extNodal3D u (a.1 + 1) (b.1 + 1) d * Fy b) * Fx a by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring]
    congr 1
    exact h1d j (leftHatVar1D j.1 y₀ Δy y) (rightHatVar1D j.1 y₀ Δy y)
      (fun k ↦ extNodal3D u (a.1 + 1) k d) Fy (extNodal3D_zero_snd u _ _)
      (extNodal3D_add_one_snd u _ _) fun b ↦ by simp only [Fy, cellHatVar1D_def]
  have hy_all : ∀ a : Fin m,
      (∑ b : Fin m,
        (extNodal3D u (a.1 + 1) (b.1 + 1) l.1 * leftHatVar1D l.1 z₀ Δz z +
          extNodal3D u (a.1 + 1) (b.1 + 1) (l.1 + 1) * rightHatVar1D l.1 z₀ Δz z) *
          (Fx a * Fy b)) =
        (extNodal3D u (a.1 + 1) j.1 l.1 * leftHatVar1D j.1 y₀ Δy y * leftHatVar1D l.1 z₀ Δz z +
          extNodal3D u (a.1 + 1) (j.1 + 1) l.1 * rightHatVar1D j.1 y₀ Δy y *
            leftHatVar1D l.1 z₀ Δz z +
          extNodal3D u (a.1 + 1) j.1 (l.1 + 1) * leftHatVar1D j.1 y₀ Δy y *
            rightHatVar1D l.1 z₀ Δz z +
          extNodal3D u (a.1 + 1) (j.1 + 1) (l.1 + 1) * rightHatVar1D j.1 y₀ Δy y *
            rightHatVar1D l.1 z₀ Δz z) * Fx a := fun a ↦ by
    have hadd : ∀ b : Fin m,
        (extNodal3D u (a.1 + 1) (b.1 + 1) l.1 * leftHatVar1D l.1 z₀ Δz z +
          extNodal3D u (a.1 + 1) (b.1 + 1) (l.1 + 1) * rightHatVar1D l.1 z₀ Δz z) *
          (Fx a * Fy b) =
        (extNodal3D u (a.1 + 1) (b.1 + 1) l.1 * (Fx a * Fy b)) * leftHatVar1D l.1 z₀ Δz z +
          (extNodal3D u (a.1 + 1) (b.1 + 1) (l.1 + 1) * (Fx a * Fy b)) *
            rightHatVar1D l.1 z₀ Δz z := fun b ↦ by ring
    rw [Finset.sum_congr rfl fun b _ ↦ hadd b, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hsplit_y a l.1, hsplit_y a (l.1 + 1)]
    ring
  simp_rw [hy_all]
  have hx_term : ∀ (b' d' : ℕ),
      (∑ a : Fin m, extNodal3D u (a.1 + 1) b' d' * Fx a) =
        extNodal3D u i.1 b' d' * leftHatVar1D i.1 x₀ Δx x +
          extNodal3D u (i.1 + 1) b' d' * rightHatVar1D i.1 x₀ Δx x := fun b' d' ↦
    h1d i (leftHatVar1D i.1 x₀ Δx x) (rightHatVar1D i.1 x₀ Δx x)
      (fun k ↦ extNodal3D u k b' d') Fx (extNodal3D_zero_fst u _ _)
      (extNodal3D_add_one_fst u _ _) fun a ↦ by simp only [Fx, cellHatVar1D_def]
  simp only [add_mul, Finset.sum_add_distrib]
  have hm : ∀ (b' d' : ℕ) (w₁ w₂ : ℝ),
      (∑ a : Fin m, extNodal3D u (a.1 + 1) b' d' * w₁ * w₂ * Fx a) =
        (∑ a : Fin m, extNodal3D u (a.1 + 1) b' d' * Fx a) * (w₁ * w₂) := fun b' d' w₁ w₂ ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hm]
  rw [hx_term j.1 l.1, hx_term (j.1 + 1) l.1, hx_term j.1 (l.1 + 1), hx_term (j.1 + 1) (l.1 + 1),
    q1CellInterp3D_def]
  ring

/-- 27-point `(1, 2, 1) ⊗ (1, 2, 1) ⊗ (1, 2, 1)` scalar stencil on `ℕ → ℕ → ℕ → ℝ` arising from
8-node brick flux averaging on a uniform 3D grid. -/
noncomputable def stencilN3DReal (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) : ℝ :=
  ∑ a ∈ ({0, 1, 2} : Finset ℕ), ∑ b ∈ ({0, 1, 2} : Finset ℕ), ∑ c ∈ ({0, 1, 2} : Finset ℕ),
    (if a = 1 then (2 : ℝ) else 1) * (if b = 1 then (2 : ℝ) else 1) *
      (if c = 1 then (2 : ℝ) else 1) * B (i + a) (j + b) (l + c)

theorem stencilN3DReal_def (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) :
    stencilN3DReal B i j l =
      ∑ a ∈ ({0, 1, 2} : Finset ℕ), ∑ b ∈ ({0, 1, 2} : Finset ℕ), ∑ c ∈ ({0, 1, 2} : Finset ℕ),
        (if a = 1 then (2 : ℝ) else 1) * (if b = 1 then (2 : ℝ) else 1) *
          (if c = 1 then (2 : ℝ) else 1) * B (i + a) (j + b) (l + c) := rfl

/-- Proposed 3D `Q_1` weak-form mass RHS integral on a graded brick mesh:
sums the cell integral of `elementalAvg3D B` against the trilinear node test function
`cellHatVar1D i p₁ * cellHatVar1D j p₂ * cellHatVar1D l p₃`. -/
noncomputable def weakAvgMass3DVar (m : ℕ) (x₀ y₀ z₀ : ℝ) (Δx Δy Δz : ℕ → ℝ)
    (B : ℕ → ℕ → ℕ → ℝ) (p : Fin m × Fin m × Fin m) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
    ∫ x in cumulGridNode x₀ Δx i.1..cumulGridNode x₀ Δx (i.1 + 1),
      ∫ y in cumulGridNode y₀ Δy j.1..cumulGridNode y₀ Δy (j.1 + 1),
        ∫ z in cumulGridNode z₀ Δz l.1..cumulGridNode z₀ Δz (l.1 + 1),
          elementalAvg3D B i.1 j.1 l.1 *
            (cellHatVar1D i p.1 x₀ Δx x * cellHatVar1D j p.2.1 y₀ Δy y *
              cellHatVar1D l p.2.2 z₀ Δz z)

theorem weakAvgMass3DVar_def (m : ℕ) (x₀ y₀ z₀ : ℝ) (Δx Δy Δz : ℕ → ℝ)
    (B : ℕ → ℕ → ℕ → ℝ) (p : Fin m × Fin m × Fin m) :
    weakAvgMass3DVar m x₀ y₀ z₀ Δx Δy Δz B p =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        ∫ x in cumulGridNode x₀ Δx i.1..cumulGridNode x₀ Δx (i.1 + 1),
          ∫ y in cumulGridNode y₀ Δy j.1..cumulGridNode y₀ Δy (j.1 + 1),
            ∫ z in cumulGridNode z₀ Δz l.1..cumulGridNode z₀ Δz (l.1 + 1),
              elementalAvg3D B i.1 j.1 l.1 *
                (cellHatVar1D i p.1 x₀ Δx x * cellHatVar1D j p.2.1 y₀ Δy y *
                  cellHatVar1D l p.2.2 z₀ Δz z) := rfl

private lemma integral_cellHatVar1D_pair (x₀ : ℝ) {Δ : ℕ → ℝ} {m : ℕ}
    (hΔ : ∀ k, Δ k ≠ 0) (p : Fin m) :
    (∫ x in cumulGridNode x₀ Δ p.1..cumulGridNode x₀ Δ (p.1 + 1),
        cellHatVar1D p.castSucc p x₀ Δ x) = Δ p.1 / 2 ∧
      (∫ x in cumulGridNode x₀ Δ (p.1 + 1)..cumulGridNode x₀ Δ (p.1 + 2),
        cellHatVar1D p.succ p x₀ Δ x) = Δ (p.1 + 1) / 2 := by
  have h1 : cellHatVar1D p.castSucc p x₀ Δ = rightHatVar1D p.1 x₀ Δ := by
    ext x; simp [cellHatVar1D_def]
  have h2 : cellHatVar1D p.succ p x₀ Δ = leftHatVar1D (p.1 + 1) x₀ Δ := by
    ext x
    simp only [cellHatVar1D_def, Fin.val_succ, show p.1 ≠ p.1 + 1 by omega, ite_false, ite_true]
  constructor
  · rw [h1]; exact integral_rightHatVar1D p.1 x₀ (hΔ p.1)
  · rw [h2]; exact integral_leftHatVar1D (p.1 + 1) x₀ (hΔ (p.1 + 1))

/-- **Exact graded brick weak-form RHS formula**:
for any nonzero layer widths `Δx, Δy, Δz`, `weakAvgMass3DVar` at interior node `(p₁, p₂, p₃)`
equals the layer-width-weighted 8-cell sum over `(p₁ + a, p₂ + b, p₃ + c)` (`a, b, c ∈ {0, 1}`). -/
theorem weakAvgMass3DVar_eq_weightedSum (m : ℕ) (x₀ y₀ z₀ : ℝ) {Δx Δy Δz : ℕ → ℝ}
    (hx : ∀ k, Δx k ≠ 0) (hy : ∀ k, Δy k ≠ 0) (hz : ∀ k, Δz k ≠ 0)
    (B : ℕ → ℕ → ℕ → ℝ) (p : Fin m × Fin m × Fin m) :
    weakAvgMass3DVar m x₀ y₀ z₀ Δx Δy Δz B p =
      ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ), ∑ c ∈ ({0, 1} : Finset ℕ),
        (Δx (p.1.1 + a) * Δy (p.2.1.1 + b) * Δz (p.2.2.1 + c) / 8) *
          elementalAvg3D B (p.1.1 + a) (p.2.1.1 + b) (p.2.2.1 + c) := by
  rw [weakAvgMass3DVar_def]
  let F : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ := fun i j l ↦
    elementalAvg3D B i.1 j.1 l.1 *
      ((∫ x in cumulGridNode x₀ Δx i.1..cumulGridNode x₀ Δx (i.1 + 1),
          cellHatVar1D i p.1 x₀ Δx x) *
        (∫ y in cumulGridNode y₀ Δy j.1..cumulGridNode y₀ Δy (j.1 + 1),
          cellHatVar1D j p.2.1 y₀ Δy y) *
        (∫ z in cumulGridNode z₀ Δz l.1..cumulGridNode z₀ Δz (l.1 + 1),
          cellHatVar1D l p.2.2 z₀ Δz z))
  have hcell : ∀ i j l : Fin (m + 1),
      (∫ x in cumulGridNode x₀ Δx i.1..cumulGridNode x₀ Δx (i.1 + 1),
        ∫ y in cumulGridNode y₀ Δy j.1..cumulGridNode y₀ Δy (j.1 + 1),
          ∫ z in cumulGridNode z₀ Δz l.1..cumulGridNode z₀ Δz (l.1 + 1),
            elementalAvg3D B i.1 j.1 l.1 *
              (cellHatVar1D i p.1 x₀ Δx x * cellHatVar1D j p.2.1 y₀ Δy y *
                cellHatVar1D l p.2.2 z₀ Δz z)) = F i j l := fun i j l ↦
    integral_brick_term_prod _ _ _ _ _ _ _ _ _ _ _ _ _
  simp_rw [hcell]
  have hF0 : ∀ i j l : Fin (m + 1),
      ((i.1 ≠ p.1.1 ∧ i.1 ≠ p.1.1 + 1) ∨ (j.1 ≠ p.2.1.1 ∧ j.1 ≠ p.2.1.1 + 1) ∨
        (l.1 ≠ p.2.2.1 ∧ l.1 ≠ p.2.2.1 + 1)) → F i j l = 0 := by
    intro i j l hc
    dsimp only [F]
    rcases hc with ⟨hi1, hi2⟩ | ⟨hj1, hj2⟩ | ⟨hl1, hl2⟩
    · simp [cellHatVar1D_eq_zero_of_ne hi1 hi2]
    · simp [cellHatVar1D_eq_zero_of_ne hj1 hj2]
    · simp [cellHatVar1D_eq_zero_of_ne hl1 hl2]
  rw [sum_fin_succ_pair3D p.1 _ fun i hi1 hi2 ↦
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ hF0 i j l (Or.inl ⟨hi1, hi2⟩)]
  have hsum2 : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), ∑ l : Fin (m + 1), F i j l) =
        (F i p.2.1.castSucc p.2.2.castSucc + F i p.2.1.castSucc p.2.2.succ) +
          (F i p.2.1.succ p.2.2.castSucc + F i p.2.1.succ p.2.2.succ) := fun i ↦ by
    rw [sum_fin_succ_pair3D p.2.1 _ fun j hj1 hj2 ↦
        Finset.sum_eq_zero fun l _ ↦ hF0 i j l (Or.inr (Or.inl ⟨hj1, hj2⟩)),
      sum_fin_succ_pair3D p.2.2 _ fun l hl1 hl2 ↦
        hF0 i p.2.1.castSucc l (Or.inr (Or.inr ⟨hl1, hl2⟩)),
      sum_fin_succ_pair3D p.2.2 _ fun l hl1 hl2 ↦
        hF0 i p.2.1.succ l (Or.inr (Or.inr ⟨hl1, hl2⟩))]
  rw [hsum2, hsum2]
  obtain ⟨hx0, hx1⟩ := integral_cellHatVar1D_pair x₀ hx p.1
  obtain ⟨hy0, hy1⟩ := integral_cellHatVar1D_pair y₀ hy p.2.1
  obtain ⟨hz0, hz1⟩ := integral_cellHatVar1D_pair z₀ hz p.2.2
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by norm_num
  have h02 : ∀ f : ℕ → ℝ, (∑ x ∈ ({0, 1} : Finset ℕ), f x) = f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert h01, Finset.sum_singleton]
  simp_rw [h02]
  dsimp only [F]
  have hcast : ∀ {n : ℕ} (k : Fin n), k.castSucc.1 = k.1 ∧ k.succ.1 = k.1 + 1 :=
    fun k ↦ ⟨rfl, rfl⟩
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [hx0, hx1, hy0, hy1, hz0, hz1]
  simp only [add_zero]
  ring

/-- **Uniform 3D brick weak-form equivalence**: on uniform cell widths `Δx₀, Δy₀, Δz₀ ≠ 0`,
`weakAvgMass3DVar` simplifies to `(Δx₀ * Δy₀ * Δz₀ / 64) * stencilN3DReal B p₁ p₂ p₃`. -/
theorem weakAvgMass3D_eq_stencil (m : ℕ) (x₀ y₀ z₀ : ℝ)
    {Δx₀ Δy₀ Δz₀ : ℝ} (hx : Δx₀ ≠ 0) (hy : Δy₀ ≠ 0) (hz : Δz₀ ≠ 0)
    (B : ℕ → ℕ → ℕ → ℝ) (p : Fin m × Fin m × Fin m) :
    weakAvgMass3DVar m x₀ y₀ z₀ (fun _ ↦ Δx₀) (fun _ ↦ Δy₀) (fun _ ↦ Δz₀) B p =
      (Δx₀ * Δy₀ * Δz₀ / 64) * stencilN3DReal B p.1.1 p.2.1.1 p.2.2.1 := by
  rw [weakAvgMass3DVar_eq_weightedSum m x₀ y₀ z₀ (fun _ ↦ hx) (fun _ ↦ hy) (fun _ ↦ hz) B p,
    stencilN3DReal_def]
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by norm_num
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by norm_num
  have h012 : (0 : ℕ) ∉ insert (1 : ℕ) ({2} : Finset ℕ) := by norm_num
  have s2 : ∀ f : ℕ → ℝ, (∑ x ∈ ({0, 1} : Finset ℕ), f x) = f 0 + f 1 := fun f ↦ by
    rw [Finset.sum_insert h01, Finset.sum_singleton]
  have s3 : ∀ f : ℕ → ℝ, (∑ x ∈ ({0, 1, 2} : Finset ℕ), f x) = f 0 + f 1 + f 2 := fun f ↦ by
    rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]
  simp_rw [s2, s3]
  simp only [elementalAvg3D_apply, add_zero]
  simp_rw [show p.1.1 + 1 + 1 = p.1.1 + 2 by omega, show p.2.1.1 + 1 + 1 = p.2.1.1 + 2 by omega,
    show p.2.2.1 + 1 + 1 = p.2.2.1 + 2 by omega]
  norm_num
  ring

end BrickWeakForm3D

/-! ### 3. 3D Bilateral Z-Transform, Separable Stencils, and `(Z_1 + 1)² (Z_2 + 1)² (Z_3 + 1)²` -/

section ZTransform3D

/-- The bilateral 3D Z-transform of `X : ℤ → ℤ → ℤ → ℂ` at `(z₁, z₂, z₃)`. -/
noncomputable def zTransform3D (X : ℤ → ℤ → ℤ → ℂ) (z₁ z₂ z₃ : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ × ℤ, X p.1 p.2.1 p.2.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2.1) * z₃ ^ (-p.2.2)

theorem zTransform3D_def (X : ℤ → ℤ → ℤ → ℂ) (z₁ z₂ z₃ : ℂ) :
    zTransform3D X z₁ z₂ z₃ =
      ∑' p : ℤ × ℤ × ℤ, X p.1 p.2.1 p.2.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2.1) * z₃ ^ (-p.2.2) := rfl

/-- Summability predicate for `zTransform3D X z₁ z₂ z₃`. -/
def zTransform3DSummable (X : ℤ → ℤ → ℤ → ℂ) (z₁ z₂ z₃ : ℂ) : Prop :=
  Summable (fun p : ℤ × ℤ × ℤ ↦ X p.1 p.2.1 p.2.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2.1) * z₃ ^ (-p.2.2))

theorem zTransform3DSummable_def (X : ℤ → ℤ → ℤ → ℂ) (z₁ z₂ z₃ : ℂ) :
    zTransform3DSummable X z₁ z₂ z₃ =
      Summable (fun p : ℤ × ℤ × ℤ ↦
        X p.1 p.2.1 p.2.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2.1) * z₃ ^ (-p.2.2)) := rfl

@[simp]
theorem zTransform3DSummable_iff (X : ℤ → ℤ → ℤ → ℂ) (z₁ z₂ z₃ : ℂ) :
    zTransform3DSummable X z₁ z₂ z₃ ↔
      Summable (fun p : ℤ × ℤ × ℤ ↦
        X p.1 p.2.1 p.2.2 * z₁ ^ (-p.1) * z₂ ^ (-p.2.1) * z₃ ^ (-p.2.2)) := Iff.rfl

/-- Extensionality of `zTransform3D` under pointwise sequence equality. -/
theorem zTransform3D_congr {X Y : ℤ → ℤ → ℤ → ℂ} {z₁ z₂ z₃ : ℂ}
    (h : ∀ i j l : ℤ, X i j l = Y i j l) :
    zTransform3D X z₁ z₂ z₃ = zTransform3D Y z₁ z₂ z₃ :=
  tsum_congr fun p ↦ by rw [h p.1 p.2.1 p.2.2]

/-- Every finitely supported 3D sequence is `zTransform3DSummable` everywhere on `ℂ³`. -/
theorem zTransform3DSummable_of_finite_support {X : ℤ → ℤ → ℤ → ℂ}
    (hX : (Function.support (fun p : ℤ × ℤ × ℤ ↦ X p.1 p.2.1 p.2.2)).Finite)
    (z₁ z₂ z₃ : ℂ) : zTransform3DSummable X z₁ z₂ z₃ := by
  rw [zTransform3DSummable_iff]
  refine summable_of_hasFiniteSupport (hX.subset fun p hp ↦ ?_)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢
  exact hp.1.1.1

/-- Scalar multiplication preserves `zTransform3DSummable`. -/
theorem zTransform3DSummable.const_mul {X : ℤ → ℤ → ℤ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hX : zTransform3DSummable X z₁ z₂ z₃) (c : ℂ) :
    zTransform3DSummable (fun i j l ↦ c * X i j l) z₁ z₂ z₃ := by
  rw [zTransform3DSummable_iff] at hX ⊢
  simpa only [mul_assoc] using hX.mul_left c

/-- Finite sums of 3D Z-transform summable sequences are 3D Z-transform summable. -/
theorem zTransform3DSummable_finset_sum {ι : Type*} {s : Finset ι} {X : ι → ℤ → ℤ → ℤ → ℂ}
    {z₁ z₂ z₃ : ℂ} (hX : ∀ i ∈ s, zTransform3DSummable (X i) z₁ z₂ z₃) :
    zTransform3DSummable (fun a b c ↦ ∑ i ∈ s, X i a b c) z₁ z₂ z₃ := by
  rw [zTransform3DSummable_iff]; simp_rw [Finset.sum_mul]
  exact summable_sum fun i hi ↦ (zTransform3DSummable_iff (X i) z₁ z₂ z₃).1 (hX i hi)

/-- Scalar homogeneity of `zTransform3D`. -/
theorem zTransform3D_const_mul (c : ℂ) (X : ℤ → ℤ → ℤ → ℂ) (z₁ z₂ z₃ : ℂ) :
    zTransform3D (fun i j l ↦ c * X i j l) z₁ z₂ z₃ = c * zTransform3D X z₁ z₂ z₃ := by
  rw [zTransform3D_def, zTransform3D_def, ← tsum_mul_left]
  exact tsum_congr fun p ↦ by ring

/-- Linearity of `zTransform3D` over finite sums of 3D Z-transform summable sequences. -/
theorem zTransform3D_finset_sum {ι : Type*} {s : Finset ι} {X : ι → ℤ → ℤ → ℤ → ℂ}
    {z₁ z₂ z₃ : ℂ} (hX : ∀ i ∈ s, zTransform3DSummable (X i) z₁ z₂ z₃) :
    zTransform3D (fun a b c ↦ ∑ i ∈ s, X i a b c) z₁ z₂ z₃ =
      ∑ i ∈ s, zTransform3D (X i) z₁ z₂ z₃ := by
  simp only [zTransform3D_def, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun i hi ↦ (zTransform3DSummable_iff (X i) z₁ z₂ z₃).1 (hX i hi)

private lemma shift3D_term_eq (X : ℤ → ℤ → ℤ → ℂ) {z₁ z₂ z₃ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (j k l : ℤ) :
    (fun p : ℤ × ℤ × ℤ ↦ X (p.1 + j) (p.2.1 + k) (p.2.2 + l) *
        z₁ ^ (-p.1) * z₂ ^ (-p.2.1) * z₃ ^ (-p.2.2)) =
      fun p : ℤ × ℤ × ℤ ↦ (z₁ ^ j * z₂ ^ k * z₃ ^ l) *
        (X (p.1 + j) (p.2.1 + k) (p.2.2 + l) * z₁ ^ (-(p.1 + j)) *
          z₂ ^ (-(p.2.1 + k)) * z₃ ^ (-(p.2.2 + l))) := by
  ext p
  have h1 : z₁ ^ (-p.1) = z₁ ^ j * z₁ ^ (-(p.1 + j)) := by rw [← zpow_add₀ hz₁]; congr 1; ring
  have h2 : z₂ ^ (-p.2.1) = z₂ ^ k * z₂ ^ (-(p.2.1 + k)) := by
    rw [← zpow_add₀ hz₂]; congr 1; ring
  have h3 : z₃ ^ (-p.2.2) = z₃ ^ l * z₃ ^ (-(p.2.2 + l)) := by
    rw [← zpow_add₀ hz₃]; congr 1; ring
  rw [h1, h2, h3]; ring

/-- Integer index shifts preserve 3D Z-transform summability for `z₁, z₂, z₃ ≠ 0`. -/
theorem zTransform3DSummable_shift_iff {X : ℤ → ℤ → ℤ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (j k l : ℤ) :
    zTransform3DSummable (fun a b c ↦ X (a + j) (b + k) (c + l)) z₁ z₂ z₃ ↔
      zTransform3DSummable X z₁ z₂ z₃ := by
  rw [zTransform3DSummable_iff, zTransform3DSummable_iff, shift3D_term_eq X hz₁ hz₂ hz₃ j k l,
    summable_mul_left_iff (mul_ne_zero (mul_ne_zero (zpow_ne_zero j hz₁) (zpow_ne_zero k hz₂))
      (zpow_ne_zero l hz₃))]
  exact (Equiv.prodCongr (Equiv.addRight j)
      (Equiv.prodCongr (Equiv.addRight k) (Equiv.addRight l))).summable_iff
    (f := fun q : ℤ × ℤ × ℤ ↦ X q.1 q.2.1 q.2.2 * z₁ ^ (-q.1) * z₂ ^ (-q.2.1) * z₃ ^ (-q.2.2))

/-- 3D bilateral forward-shift property of `zTransform3D` for `z₁, z₂, z₃ ≠ 0`. -/
theorem zTransform3D_shift_add (X : ℤ → ℤ → ℤ → ℂ) {z₁ z₂ z₃ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (j k l : ℤ) :
    zTransform3D (fun a b c ↦ X (a + j) (b + k) (c + l)) z₁ z₂ z₃ =
      z₁ ^ j * z₂ ^ k * z₃ ^ l * zTransform3D X z₁ z₂ z₃ := by
  rw [zTransform3D_def, zTransform3D_def, shift3D_term_eq X hz₁ hz₂ hz₃ j k l, tsum_mul_left]
  congr 1
  exact (Equiv.prodCongr (Equiv.addRight j)
      (Equiv.prodCongr (Equiv.addRight k) (Equiv.addRight l))).tsum_eq
    (fun q : ℤ × ℤ × ℤ ↦ X q.1 q.2.1 q.2.2 * z₁ ^ (-q.1) * z₂ ^ (-q.2.1) * z₃ ^ (-q.2.2))

/-- Apply a finitely supported 3D stencil `c : (ℤ × ℤ × ℤ) →₀ ℂ` to `X : ℤ → ℤ → ℤ → ℂ`. -/
def stencilApply3D (c : (ℤ × ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℤ → ℂ) (i j l : ℤ) : ℂ :=
  ∑ p ∈ c.support, c p * X (i + p.1) (j + p.2.1) (l + p.2.2)

theorem stencilApply3D_def (c : (ℤ × ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℤ → ℂ) :
    stencilApply3D c X =
      fun i j l ↦ ∑ p ∈ c.support, c p * X (i + p.1) (j + p.2.1) (l + p.2.2) := rfl

@[simp, grind =]
theorem stencilApply3D_apply (c : (ℤ × ℤ × ℤ) →₀ ℂ) (X : ℤ → ℤ → ℤ → ℂ) (i j l : ℤ) :
    stencilApply3D c X i j l = ∑ p ∈ c.support, c p * X (i + p.1) (j + p.2.1) (l + p.2.2) := rfl

/-- Trivariate Laurent symbol of a finitely supported 3D stencil `c : (ℤ × ℤ × ℤ) →₀ ℂ`. -/
noncomputable def stencilSymbol3D (c : (ℤ × ℤ × ℤ) →₀ ℂ) (z₁ z₂ z₃ : ℂ) : ℂ :=
  ∑ p ∈ c.support, c p * z₁ ^ p.1 * z₂ ^ p.2.1 * z₃ ^ p.2.2

theorem stencilSymbol3D_def (c : (ℤ × ℤ × ℤ) →₀ ℂ) (z₁ z₂ z₃ : ℂ) :
    stencilSymbol3D c z₁ z₂ z₃ =
      ∑ p ∈ c.support, c p * z₁ ^ p.1 * z₂ ^ p.2.1 * z₃ ^ p.2.2 := rfl

/-- **3D finite-stencil convolution theorem**: for `z₁, z₂, z₃ ≠ 0` and 3D Z-transform summable
`X`, `zTransform3D (stencilApply3D c X) z₁ z₂ z₃ = stencilSymbol3D c z₁ z₂ z₃ * zTransform3D X`. -/
theorem zTransform3D_stencilApply3D (c : (ℤ × ℤ × ℤ) →₀ ℂ) {X : ℤ → ℤ → ℤ → ℂ}
    {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0)
    (hX : zTransform3DSummable X z₁ z₂ z₃) :
    zTransform3D (stencilApply3D c X) z₁ z₂ z₃ =
      stencilSymbol3D c z₁ z₂ z₃ * zTransform3D X z₁ z₂ z₃ := by
  have hshift : ∀ p ∈ c.support, zTransform3DSummable
      (fun a b d ↦ c p * X (a + p.1) (b + p.2.1) (d + p.2.2)) z₁ z₂ z₃ :=
    fun p _ ↦ ((zTransform3DSummable_shift_iff hz₁ hz₂ hz₃ p.1 p.2.1 p.2.2).mpr hX).const_mul (c p)
  rw [zTransform3D_congr (fun a b d ↦ stencilApply3D_apply c X a b d),
    zTransform3D_finset_sum hshift, stencilSymbol3D_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [zTransform3D_const_mul, zTransform3D_shift_add X hz₁ hz₂ hz₃ p.1 p.2.1 p.2.2]; ring

/-- Separable 3D outer product `c₁ ⊗ c₂ ⊗ c₃` on `(ℤ × ℤ × ℤ) →₀ ℂ`. -/
def outerStencil3D (c₁ c₂ c₃ : ℤ →₀ ℂ) : (ℤ × ℤ × ℤ) →₀ ℂ where
  support := c₁.support ×ˢ (c₂.support ×ˢ c₃.support)
  toFun p := c₁ p.1 * c₂ p.2.1 * c₃ p.2.2
  mem_support_toFun p := by
    simp only [Finset.mem_product, Finsupp.mem_support_iff, ne_eq, mul_eq_zero, not_or,
      and_assoc]

theorem outerStencil3D_def (c₁ c₂ c₃ : ℤ →₀ ℂ) :
    (outerStencil3D c₁ c₂ c₃ : ℤ × ℤ × ℤ → ℂ) = fun p ↦ c₁ p.1 * c₂ p.2.1 * c₃ p.2.2 := rfl

@[simp, grind =]
theorem outerStencil3D_apply (c₁ c₂ c₃ : ℤ →₀ ℂ) (p : ℤ × ℤ × ℤ) :
    outerStencil3D c₁ c₂ c₃ p = c₁ p.1 * c₂ p.2.1 * c₃ p.2.2 := rfl

@[simp]
theorem outerStencil3D_support (c₁ c₂ c₃ : ℤ →₀ ℂ) :
    (outerStencil3D c₁ c₂ c₃).support = c₁.support ×ˢ (c₂.support ×ˢ c₃.support) := rfl

/-- **Separable 3D symbol factorization**: `stencilSymbol3D (outerStencil3D c₁ c₂ c₃)` factors as
the product of the 1D symbols of `c₁`, `c₂`, and `c₃`. -/
theorem stencilSymbol3D_outerStencil3D (c₁ c₂ c₃ : ℤ →₀ ℂ) (z₁ z₂ z₃ : ℂ) :
    stencilSymbol3D (outerStencil3D c₁ c₂ c₃) z₁ z₂ z₃ =
      (∑ i ∈ c₁.support, c₁ i * z₁ ^ i) * (∑ j ∈ c₂.support, c₂ j * z₂ ^ j) *
        (∑ l ∈ c₃.support, c₃ l * z₃ ^ l) := by
  simp only [stencilSymbol3D_def, outerStencil3D_support, outerStencil3D_apply,
    Finset.sum_product]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : (c₁ i * z₁ ^ i * ∑ j ∈ c₂.support, c₂ j * z₂ ^ j) =
      ∑ j ∈ c₂.support, c₁ i * z₁ ^ i * (c₂ j * z₂ ^ j) := Finset.mul_sum ..
  rw [hinner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- 3D 27-point `(1, 2, 1)³` proposed brick averaging stencil `outerStencil3D cAvg1D cAvg1D cAvg1D`.
-/
noncomputable def n3DStencil3D : (ℤ × ℤ × ℤ) →₀ ℂ := outerStencil3D cAvg1D cAvg1D cAvg1D

theorem n3DStencil3D_def : n3DStencil3D = outerStencil3D cAvg1D cAvg1D cAvg1D := rfl

private lemma cAvg1D_supp3D : cAvg1D.support ⊆ {-1, 0, 1} := fun k hk ↦ by
  by_contra h
  have h' : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h
  exact (Finsupp.mem_support_iff.mp hk) (by simp [cAvg1D_def, h'.1, h'.2.1, h'.2.2])

private lemma sum_three3D (f : ℤ → ℂ) :
    (∑ k ∈ ({-1, 0, 1} : Finset ℤ), f k) = f (-1) + f 0 + f 1 := by
  have h01 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by norm_num
  have hm1 : (-1 : ℤ) ∉ insert (0 : ℤ) ({1} : Finset ℤ) := by norm_num
  rw [Finset.sum_insert hm1, Finset.sum_insert h01, Finset.sum_singleton, add_assoc]

/-- **Double `-1` zeros in all three coordinate directions**:
shifting `stencilSymbol3D n3DStencil3D` by `z₁ * z₂ * z₃` yields
`(z₁ + 1)² * (z₂ + 1)² * (z₃ + 1)²`. -/
theorem mul_stencilSymbol3D_n3D {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    z₁ * z₂ * z₃ * stencilSymbol3D n3DStencil3D z₁ z₂ z₃ =
      (z₁ + 1) ^ 2 * (z₂ + 1) ^ 2 * (z₃ + 1) ^ 2 := by
  have h1d : ∀ z : ℂ, z ≠ 0 → ∑ j ∈ cAvg1D.support, cAvg1D j * z ^ j = z⁻¹ * (z + 1) ^ 2 :=
    fun z hz ↦ by
      rw [Finset.sum_subset cAvg1D_supp3D fun j _ hj ↦ by
        simp [Finsupp.notMem_support_iff.mp hj], sum_three3D, _root_.zpow_neg_one, zpow_zero,
        zpow_one, cAvg1D_def]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      norm_num
      field_simp [hz]; ring
  rw [n3DStencil3D_def, stencilSymbol3D_outerStencil3D, h1d z₁ hz₁, h1d z₂ hz₂, h1d z₃ hz₃]
  field_simp [hz₁, hz₂, hz₃]

/-- Embed a nonnegative-octant sequence `B : ℕ → ℕ → ℕ → ℝ` into `ℤ → ℤ → ℤ → ℂ`. -/
def liftNat3D (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℤ) : ℂ :=
  if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ l then (B i.toNat j.toNat l.toNat : ℂ) else 0

theorem liftNat3D_def (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℤ) :
    liftNat3D B i j l = if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ l then (B i.toNat j.toNat l.toNat : ℂ) else 0 :=
  rfl

@[simp]
theorem liftNat3D_natCast (B : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :
    liftNat3D B a b c = (B a b c : ℂ) := by simp [liftNat3D_def]

/-- Discrete-to-real stencil bridge: applying `n3DStencil3D` to `liftNat3D B` at
`(i + 1, j + 1, l + 1)` equals `(stencilN3DReal B i j l : ℂ)`. -/
theorem stencilApply3D_n3D_liftNat3D (B : ℕ → ℕ → ℕ → ℝ) (i j l : ℕ) :
    stencilApply3D n3DStencil3D (liftNat3D B) (i + 1 : ℤ) (j + 1 : ℤ) (l + 1 : ℤ) =
      (stencilN3DReal B i j l : ℂ) := by
  rw [n3DStencil3D_def, stencilApply3D_apply, outerStencil3D_support,
    Finset.sum_subset (Finset.product_subset_product cAvg1D_supp3D
      (Finset.product_subset_product cAvg1D_supp3D cAvg1D_supp3D)) fun p _ hp ↦ by
      rw [outerStencil3D_apply]
      have h0 : cAvg1D p.1 * cAvg1D p.2.1 * cAvg1D p.2.2 = 0 := by
        by_contra hne
        exact hp (Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr
          (left_ne_zero_of_mul (left_ne_zero_of_mul hne)),
          Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr
            (right_ne_zero_of_mul (left_ne_zero_of_mul hne)),
            Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩⟩)
      simp [h0],
    Finset.sum_product]
  simp_rw [Finset.sum_product, outerStencil3D_apply, sum_three3D]
  have hc : cAvg1D (-1) = 1 ∧ cAvg1D 0 = 2 ∧ cAvg1D 1 = 1 := by
    simp [cAvg1D_def]
  simp only [hc.1, hc.2.1, hc.2.2, one_mul, mul_assoc]
  rw [stencilN3DReal_def]
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by norm_num
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by norm_num
  have h012 : (0 : ℕ) ∉ insert (1 : ℕ) ({2} : Finset ℕ) := by norm_num
  have s3r : ∀ f : ℕ → ℝ, (∑ x ∈ ({0, 1, 2} : Finset ℕ), f x) = f 0 + f 1 + f 2 := fun f ↦ by
    rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]
  have hw0 : (if (0 : ℕ) = 1 then (2 : ℝ) else 1) = 1 := by norm_num
  have hw2 : (if (2 : ℕ) = 1 then (2 : ℝ) else 1) = 1 := by norm_num
  simp only [s3r, hw0, ite_true, hw2, one_mul]
  have hi0 : (i + 1 : ℤ) + (-1 : ℤ) = (i : ℕ) := by omega
  have hi1 : (i + 1 : ℤ) + 0 = ((i + 1 : ℕ) : ℤ) := by omega
  have hi2 : (i + 1 : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) := by omega
  have hj0 : (j + 1 : ℤ) + (-1 : ℤ) = (j : ℕ) := by omega
  have hj1 : (j + 1 : ℤ) + 0 = ((j + 1 : ℕ) : ℤ) := by omega
  have hj2 : (j + 1 : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by omega
  have hl0 : (l + 1 : ℤ) + (-1 : ℤ) = (l : ℕ) := by omega
  have hl1 : (l + 1 : ℤ) + 0 = ((l + 1 : ℕ) : ℤ) := by omega
  have hl2 : (l + 1 : ℤ) + 1 = ((l + 2 : ℕ) : ℤ) := by omega
  simp only [hi0, hi1, hi2, hj0, hj1, hj2, hl0, hl1, hl2, liftNat3D_natCast, add_zero]
  push_cast; ring

end ZTransform3D

/-! ### 4. Concrete Nontrivial Graded and Uniform 3D Brick Witness -/

section ConcreteWitness3D

/-- **Concrete nontrivial 3D graded and uniform brick assembly witness**:
for `m = 2`, non-uniform graded flow-layer widths `Δz l = if l = 0 then 1/4 else 1/2`, uniform
step `h = 1/4`, and non-constant field `B a b c = (a + 1) * (b + 1) * (c^2 + 1)`, verifies
3D brick vector averaging, `Q_1` trilinear cell flux conservation, graded vs uniform
weak-form RHS integrals, `(1, 2, 1)³` stencil bridging, and 3D Z-transform double-`-1` zero
factorization at `(2, 3, 2 * I)`. -/
theorem fem3D_assembly_concrete_witness :
    let m : ℕ := 2
    let h : ℝ := 1 / 4
    let ΔzGrad : ℕ → ℝ := fun l ↦ if l = 0 then 1 / 4 else 1 / 2
    let B : ℕ → ℕ → ℕ → ℝ := fun a b c ↦ ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) ^ 2 + 1)
    let Bvec : ℕ → ℕ → ℕ → Vec3 := fun a b c ↦ WithLp.toLp 2 ![B a b c, 2 * B a b c, -B a b c]
    let p₀ : Fin m × Fin m × Fin m := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
    let X₀ : ℤ → ℤ → ℤ → ℂ := fun a b c ↦
      if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0
    elementalAvgVec3D Bvec 0 0 0 0 = 27 / 8 ∧
      elementalAvgVec3D Bvec 0 0 0 1 = 27 / 4 ∧
      elementalAvgVec3D Bvec 0 0 0 2 = -(27 / 8) ∧
      (∫ x in cumulGridNode 0 (fun _ ↦ h) 0..cumulGridNode 0 (fun _ ↦ h) 1,
        ∫ y in cumulGridNode 0 (fun _ ↦ h) 0..cumulGridNode 0 (fun _ ↦ h) 1,
          ∫ z in cumulGridNode 0 ΔzGrad 0..cumulGridNode 0 ΔzGrad 1,
            q1CellInterp3D B 0 0 0 0 0 0 (fun _ ↦ h) (fun _ ↦ h) ΔzGrad x y z) = 27 / 512 ∧
      weakAvgMass3DVar m 0 0 0 (fun _ ↦ h) (fun _ ↦ h) ΔzGrad B p₀ = 17 / 64 ∧
      weakAvgMass3DVar m 0 0 0 (fun _ ↦ h) (fun _ ↦ h) (fun _ ↦ h) B p₀ =
        (h ^ 3 / 64) * stencilN3DReal B 0 0 0 ∧
      weakAvgMass3DVar m 0 0 0 (fun _ ↦ h) (fun _ ↦ h) (fun _ ↦ h) B p₀ = 5 / 32 ∧
      stencilApply3D n3DStencil3D (liftNat3D B) 1 1 1 = (stencilN3DReal B 0 0 0 : ℂ) ∧
      zTransform3D (stencilApply3D n3DStencil3D X₀) 2 3 (2 * Complex.I) =
        stencilSymbol3D n3DStencil3D 2 3 (2 * Complex.I) ∧
      (2 : ℂ) * 3 * (2 * Complex.I) * stencilSymbol3D n3DStencil3D 2 3 (2 * Complex.I) =
        (3 : ℂ) ^ 2 * (4 : ℂ) ^ 2 * (2 * Complex.I + 1) ^ 2 := by
  intro m h ΔzGrad B Bvec p₀ X₀
  have hh : h ≠ 0 := by norm_num [h]
  have hΔz : ∀ k, ΔzGrad k ≠ 0 := fun k ↦ by dsimp only [ΔzGrad]; split_ifs <;> norm_num
  have hv0 := elementalAvgVec3D_apply_coord Bvec 0 0 0 0
  have hv1 := elementalAvgVec3D_apply_coord Bvec 0 0 0 1
  have hv2 := elementalAvgVec3D_apply_coord Bvec 0 0 0 2
  have hflux := fluxConservation_q1Cell3D B 0 0 0 0 0 0 (Δx := fun _ ↦ h) (Δy := fun _ ↦ h)
    (Δz := ΔzGrad) hh hh (hΔz 0)
  have hgrad := weakAvgMass3DVar_eq_weightedSum m 0 0 0 (fun _ ↦ hh) (fun _ ↦ hh) hΔz B p₀
  have hunif := weakAvgMass3D_eq_stencil m 0 0 0 hh hh hh B p₀
  have hfin : (Function.support (fun p : ℤ × ℤ × ℤ ↦ X₀ p.1 p.2.1 p.2.2)).Finite :=
    (Set.finite_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))).subset fun p hp ↦ by
      dsimp only [Function.mem_support, X₀] at hp
      by_contra hne
      apply hp
      change (if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0 then (1 : ℂ) else 0) = 0
      rw [ite_eq_right]
      intro ⟨h1, h2, h3⟩
      exact hne (by ext <;> simp [h1, h2, h3])
  have hX₀ : zTransform3D X₀ 2 3 (2 * Complex.I) = 1 := by
    rw [zTransform3D_def]
    rw [tsum_eq_single ((0 : ℤ), (0 : ℤ), (0 : ℤ)) fun p hp ↦ by
      have hnot : ¬ (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0) :=
        fun ⟨h1, h2, h3⟩ ↦ hp (by ext <;> simp [h1, h2, h3])
      simp [X₀, hnot]]
    simp [X₀]
  have hconv := zTransform3D_stencilApply3D n3DStencil3D
    (by norm_num : (2 : ℂ) ≠ 0) (by norm_num : (3 : ℂ) ≠ 0)
    (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (zTransform3DSummable_of_finite_support hfin 2 3 (2 * Complex.I))
  have hsym := mul_stencilSymbol3D_n3D (z₁ := (2 : ℂ)) (z₂ := (3 : ℂ)) (z₃ := 2 * Complex.I)
    (by norm_num) (by norm_num) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by norm_num
  have h12 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by norm_num
  have h012 : (0 : ℕ) ∉ insert (1 : ℕ) ({2} : Finset ℕ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv0, elementalAvg3D_apply]; norm_num [Bvec, B]
  · rw [hv1, elementalAvg3D_apply]; norm_num [Bvec, B]
  · rw [hv2, elementalAvg3D_apply]; norm_num [Bvec, B]
  · rw [hflux, elementalAvg3D_apply]; norm_num [h, ΔzGrad, B]
  · rw [hgrad]
    simp only [p₀, zero_add]
    repeat rw [Finset.sum_insert h01, Finset.sum_singleton]
    simp only [elementalAvg3D_apply]
    norm_num [h, ΔzGrad, B]
  · dsimp only [p₀] at hunif; rw [hunif]; ring
  · rw [hunif, stencilN3DReal_def]
    have s3 : ∀ f : ℕ → ℝ, (∑ x ∈ ({0, 1, 2} : Finset ℕ), f x) = f 0 + f 1 + f 2 := fun f ↦ by
      rw [Finset.sum_insert h012, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]
    simp only [p₀, zero_add, s3]
    norm_num [h, B]
  · exact stencilApply3D_n3D_liftNat3D B 0 0 0
  · rw [hconv, hX₀, mul_one]
  · rw [hsym]; norm_num

end ConcreteWitness3D

end Papers.arxiv_1608_01185
