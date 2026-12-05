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

public import PaperLib.Analysis.ZTransform.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import Papers.arxiv_1608_01185.GoverningEquations

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-Dimensional Stable Galerkin Finite Element Scheme and Z-Transform Analysis

Formalization of Section 2.1 of Subramanian–Kumar (`arXiv:1608.01185v2`):

1. **1D `P_1` weak-form FEM assembly (Eqs. (4), (8), (9))**:
   cell-by-cell `intervalIntegral` assembly on `gridNode1D z₀ Δz k` with `Matrix.cellHat1D`,
   zero-boundary extension `extNodal`, arbitrary nodal sequences, convection matrix
   `p1Convection1D`, standard Galerkin RHS (Eq. (4)), and elemental midpoint average
   `elementalAvg1D` (Eqs. (8)–(9)).
2. **General weighted average characterization (Eqs. (7)–(8))**:
   `α ≠ 0`, `α = γ`, and `IsRoot (weightedAvgPoly α β γ) (-1)` uniquely force `β = 2 * α`,
   `γ = α`, a double zero `C α * (X + 1) ^ 2`, and the midpoint average.
3. **1D Z-transform transfer functions, pole-zero cancellation, and pole signs**:
   stencils `convDiffLhsStencil`, `galerkinRhsStencil1D`, `proposedRhsStencil1D`, rational
   transfer theorems via `Complex.zTransform1D_div_eq_of_stencilApply1D_eq`, exact roots
   `-2 + √3` and `-2 - √3` (rounded in Eq. (6) to `-0.27` and `-3.73`) for `Z ^ 2 + 4 * Z + 1`,
   `Pe → ∞` limits (Eqs. (6), (10)–(11)), and pole-sign bounds (line 138).
4. **Concrete nontrivial witnesses**:
   `m = 2, Pe = 2, Δz = 1 / 4` FEM assembly and `z = 2 * I` Z-transform ratio witnesses.

## Main declarations

* `Papers.arxiv_1608_01185.extNodal`, `Papers.arxiv_1608_01185.leftHat1D`,
  `Papers.arxiv_1608_01185.rightHat1D`,
  `Papers.arxiv_1608_01185.p1CellInterp1D`, `Papers.arxiv_1608_01185.p1CellInterpDeriv1D`,
  `Papers.arxiv_1608_01185.elementalAvg1D`, `Papers.arxiv_1608_01185.p1Convection1D`.
* `Papers.arxiv_1608_01185.sum_integral_cellHatDeriv1D_mul_cellHat1D`,
  `Papers.arxiv_1608_01185.weakForm1DLhs_seq`, `Papers.arxiv_1608_01185.weakForm1DLhs_interior`,
  `Papers.arxiv_1608_01185.weakForm1DLhs_interior_eq_matrix`,
  `Papers.arxiv_1608_01185.galerkinWeakForm1DRhs`,
  `Papers.arxiv_1608_01185.galerkinMass1D_interior_eq_matrix`,
  `Papers.arxiv_1608_01185.proposedWeakForm1DRhs`.
* `Papers.arxiv_1608_01185.generalWeightedAvg`, `Papers.arxiv_1608_01185.weightedAvgPoly`,
  `Papers.arxiv_1608_01185.weightedAvg_characterization`.
* `Papers.arxiv_1608_01185.convDiffLhsStencil`, `Papers.arxiv_1608_01185.galerkinRhsStencil1D`,
  `Papers.arxiv_1608_01185.proposedRhsStencil1D`,
  `Papers.arxiv_1608_01185.galerkin_zTransform1D_transfer`,
  `Papers.arxiv_1608_01185.galerkinNumPoly1D_roots_iff`,
  `Papers.arxiv_1608_01185.galerkinNumPoly1D_root_bounds`,
  `Papers.arxiv_1608_01185.tendsto_galerkinTransfer1D_atTop`,
  `Papers.arxiv_1608_01185.proposed_zTransform1D_transfer`,
  `Papers.arxiv_1608_01185.tendsto_proposedTransfer1D_atTop`,
  `Papers.arxiv_1608_01185.pole1D_ge_one_of_nonneg_lt_one`,
  `Papers.arxiv_1608_01185.pole1D_lt_neg_one_of_one_lt`,
  `Papers.arxiv_1608_01185.tendsto_pole1D_atTop`.
* `Papers.arxiv_1608_01185.fem1D_assembly_concrete_witness`,
  `Papers.arxiv_1608_01185.zTransform1D_transfer_concrete_witness`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Section 2.1:
Eq. (4) (line 83), Eqs. (5)–(6) (lines 89–94), Eq. (7) (line 102),
Eq. (8) (line 107), Eq. (9) (line 113), Eq. (10) (line 118),
Eq. (11) (line 124), and pole-sign discussion (line 138).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

open Complex Filter Matrix MeasureTheory Polynomial Topology
open scoped intervalIntegral

/-! ### 1. Genuine 1D `P_1` Weak-Form FEM Assembly -/

section WeakForm1D

/-- Zero-boundary extension of an interior nodal vector `u : Fin m → ℝ` to `ℕ`. -/
def extNodal {m : ℕ} (u : Fin m → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ m then u ⟨k - 1, by omega⟩ else 0
theorem extNodal_def {m : ℕ} (u : Fin m → ℝ) (k : ℕ) :
    extNodal u k = if hk : 1 ≤ k ∧ k ≤ m then u ⟨k - 1, by omega⟩ else 0 := rfl
@[simp, grind =] theorem extNodal_zero {m : ℕ} (u : Fin m → ℝ) : extNodal u 0 = 0 := by
  simp [extNodal_def]
@[simp, grind =] theorem extNodal_succ_node {m : ℕ} (u : Fin m → ℝ) (i : Fin m) :
    extNodal u (i.1 + 1) = u i := by
  rw [extNodal_def]; split_ifs with hk
  · rfl
  · exact absurd ⟨by omega, i.isLt⟩ hk
@[simp, grind =] theorem extNodal_add_one_self {m : ℕ} (u : Fin m → ℝ) :
    extNodal u (m + 1) = 0 := by simp [extNodal_def]

/-- Left cell-local `P_1` nodal basis function `(z_{k+1} - z) / Δz` on cell `k`. -/
noncomputable def leftHat1D (k : ℕ) (z₀ Δz z : ℝ) : ℝ := (gridNode1D z₀ Δz (k + 1) - z) / Δz
theorem leftHat1D_def (k : ℕ) (z₀ Δz z : ℝ) :
    leftHat1D k z₀ Δz z = (gridNode1D z₀ Δz (k + 1) - z) / Δz := rfl

/-- Right cell-local `P_1` nodal basis function `(z - z_k) / Δz` on cell `k`. -/
noncomputable def rightHat1D (k : ℕ) (z₀ Δz z : ℝ) : ℝ := (z - gridNode1D z₀ Δz k) / Δz
theorem rightHat1D_def (k : ℕ) (z₀ Δz z : ℝ) :
    rightHat1D k z₀ Δz z = (z - gridNode1D z₀ Δz k) / Δz := rfl

/-- Piecewise-linear `P_1` nodal interpolant of `u : ℕ → ℝ` on cell `k`. -/
noncomputable def p1CellInterp1D (u : ℕ → ℝ) (k : ℕ) (z₀ Δz z : ℝ) : ℝ :=
  u k * leftHat1D k z₀ Δz z + u (k + 1) * rightHat1D k z₀ Δz z
theorem p1CellInterp1D_def (u : ℕ → ℝ) (k : ℕ) (z₀ Δz z : ℝ) : p1CellInterp1D u k z₀ Δz z =
    u k * leftHat1D k z₀ Δz z + u (k + 1) * rightHat1D k z₀ Δz z := rfl
@[simp, grind =] theorem p1CellInterp1D_apply (u : ℕ → ℝ) (k : ℕ) (z₀ Δz z : ℝ) :
    p1CellInterp1D u k z₀ Δz z =
      u k * leftHat1D k z₀ Δz z + u (k + 1) * rightHat1D k z₀ Δz z := rfl

/-- Constant cell-local derivative `(u (k + 1) - u k) / Δz` of `p1CellInterp1D`. -/
noncomputable def p1CellInterpDeriv1D (u : ℕ → ℝ) (k : ℕ) (Δz : ℝ) : ℝ := (u (k + 1) - u k) / Δz
theorem p1CellInterpDeriv1D_def (u : ℕ → ℝ) (k : ℕ) (Δz : ℝ) :
    p1CellInterpDeriv1D u k Δz = (u (k + 1) - u k) / Δz := rfl
@[simp, grind =] theorem p1CellInterpDeriv1D_apply (u : ℕ → ℝ) (k : ℕ) (Δz : ℝ) :
    p1CellInterpDeriv1D u k Δz = (u (k + 1) - u k) / Δz := rfl

/-- Elemental arithmetic average `(B k + B (k + 1)) / 2` on cell `k`. -/
noncomputable def elementalAvg1D (B : ℕ → ℝ) (k : ℕ) : ℝ := (B k + B (k + 1)) / 2
theorem elementalAvg1D_def (B : ℕ → ℝ) (k : ℕ) :
    elementalAvg1D B k = (B k + B (k + 1)) / 2 := rfl
@[simp, grind =] theorem elementalAvg1D_apply (B : ℕ → ℝ) (k : ℕ) :
    elementalAvg1D B k = (B k + B (k + 1)) / 2 := rfl

/-- 1D `P_1` skew-symmetric convection matrix `C_m` with `C_{i,i-1} = -1/2`, `C_{i,i+1} = 1/2`. -/
noncomputable def p1Convection1D (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if j.1 + 1 = i.1 then (-1 / 2 : ℝ) else if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0
theorem p1Convection1D_def (m : ℕ) : p1Convection1D m = Matrix.of fun i j ↦
    if j.1 + 1 = i.1 then (-1 / 2 : ℝ) else if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0 := rfl
@[simp, grind =] theorem p1Convection1D_apply (m : ℕ) (i j : Fin m) : p1Convection1D m i j =
    if j.1 + 1 = i.1 then (-1 / 2 : ℝ) else if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0 := rfl

/-- Exact derivative of `p1CellInterp1D u k z₀ Δz` at every point `z : ℝ`. -/
theorem hasDerivAt_p1CellInterp1D (u : ℕ → ℝ) (k : ℕ) (z₀ Δz z : ℝ) :
    HasDerivAt (p1CellInterp1D u k z₀ Δz) (p1CellInterpDeriv1D u k Δz) z := by
  have hl : HasDerivAt (leftHat1D k z₀ Δz) (-Δz⁻¹) z := by
    rw [show leftHat1D k z₀ Δz = fun t ↦ (gridNode1D z₀ Δz (k + 1) - t) * Δz⁻¹ by
      ext t; simp [leftHat1D_def, div_eq_mul_inv]]
    simpa using ((hasDerivAt_id z).const_sub (gridNode1D z₀ Δz (k + 1))).mul_const Δz⁻¹
  have hr : HasDerivAt (rightHat1D k z₀ Δz) Δz⁻¹ z := by
    rw [show rightHat1D k z₀ Δz = fun t ↦ (t - gridNode1D z₀ Δz k) * Δz⁻¹ by
      ext t; simp [rightHat1D_def, div_eq_mul_inv]]
    simpa using ((hasDerivAt_id z).sub_const (gridNode1D z₀ Δz k)).mul_const Δz⁻¹
  rw [show p1CellInterp1D u k z₀ Δz =
      fun t ↦ u k * leftHat1D k z₀ Δz t + u (k + 1) * rightHat1D k z₀ Δz t by
    ext t; exact p1CellInterp1D_apply u k z₀ Δz t]
  convert (hl.const_mul (u k)).add (hr.const_mul (u (k + 1))) using 1
  rw [p1CellInterpDeriv1D_apply]; ring

private lemma sum_fin_cell_pair {m : ℕ} (u : Fin m → ℝ) (k : Fin (m + 1)) (a b : ℝ) :
    ∑ j : Fin m, u j * (if j.1 = k.1 then a else if j.1 + 1 = k.1 then b else 0) =
      extNodal u k.1 * b + extNodal u (k.1 + 1) * a := by
  have hterm : ∀ j : Fin m,
      u j * (if j.1 = k.1 then a else if j.1 + 1 = k.1 then b else 0) =
        (if j.1 = k.1 then u j * a else 0) + (if j.1 + 1 = k.1 then u j * b else 0) :=
    fun j ↦ by
      by_cases h1 : j.1 = k.1
      · simp [h1]
      · by_cases h2 : j.1 + 1 = k.1 <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]
  have ha : ∑ j : Fin m, (if j.1 = k.1 then u j * a else 0) = extNodal u (k.1 + 1) * a := by
    by_cases hk : k.1 < m
    · let jk : Fin m := ⟨k.1, hk⟩
      rw [Finset.sum_eq_single_of_mem jk (Finset.mem_univ _) fun j _ hj ↦ by
        simp [show j.1 ≠ k.1 from fun h ↦ hj (Fin.ext h)], ite_eq_left_iff.mpr (fun hn ↦ by
        exact False.elim (hn rfl)), extNodal_succ_node u jk]
    · have hkm : k.1 = m := by omega
      rw [hkm, extNodal_add_one_self, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [j.isLt.ne]
  have hb : ∑ j : Fin m, (if j.1 + 1 = k.1 then u j * b else 0) = extNodal u k.1 * b := by
    by_cases hk : 1 ≤ k.1
    · let jk : Fin m := ⟨k.1 - 1, by omega⟩
      have hjk : jk.1 + 1 = k.1 := by dsimp [jk]; omega
      rw [Finset.sum_eq_single_of_mem jk (Finset.mem_univ _) fun j _ hj ↦ by
        simp [show j.1 + 1 ≠ k.1 from fun h ↦ hj (Fin.ext (by dsimp [jk]; omega))],
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hjk)), ← extNodal_succ_node u jk, hjk]
    · have hk0 : k.1 = 0 := by omega
      rw [hk0, extNodal_zero, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
  rw [ha, hb, add_comm]

/-- Expanding an interior `P_1` nodal trial combination on cell `k` agrees with
`p1CellInterp1D (extNodal A_int)`. -/
theorem sum_mul_cellHat1D_eq_p1CellInterp1D {m : ℕ} (A_int : Fin m → ℝ)
    (k : Fin (m + 1)) (z₀ Δz z : ℝ) :
    ∑ j : Fin m, A_int j * cellHat1D k j z₀ Δz z =
      p1CellInterp1D (extNodal A_int) k.1 z₀ Δz z := by
  simp_rw [cellHat1D_def]
  simpa only [leftHat1D_def, rightHat1D_def, p1CellInterp1D_apply] using
    sum_fin_cell_pair A_int k (rightHat1D k.1 z₀ Δz z) (leftHat1D k.1 z₀ Δz z)

/-- Expanding the cell-local derivative of an interior `P_1` nodal combination agrees with
`p1CellInterpDeriv1D (extNodal A_int)`. -/
theorem sum_mul_cellHatDeriv1D_eq_p1CellInterpDeriv1D {m : ℕ} (A_int : Fin m → ℝ)
    (k : Fin (m + 1)) (Δz : ℝ) :
    ∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz =
      p1CellInterpDeriv1D (extNodal A_int) k.1 Δz := by
  simp_rw [cellHatDeriv1D_def]
  rw [sum_fin_cell_pair A_int k Δz⁻¹ (-Δz⁻¹), p1CellInterpDeriv1D_apply]; ring

private lemma sum_fin_succ_eq_pair {m : ℕ} (i : Fin m) (g : Fin (m + 1) → ℝ)
    (hg : ∀ k : Fin (m + 1), i.1 ≠ k.1 → i.1 + 1 ≠ k.1 → g k = 0) :
    ∑ k : Fin (m + 1), g k = g i.castSucc + g i.succ := by
  have hne : i.castSucc ≠ i.succ := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({i.castSucc, i.succ} : Finset (Fin (m + 1))))]
  · exact Finset.sum_pair hne
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hg k (fun h ↦ hk.1 (Fin.ext (by simp [h]))) (fun h ↦ hk.2 (Fin.ext (by simp [h])))

private lemma integral_leftHat1D (k : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0) :
    ∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), leftHat1D k z₀ Δz z = Δz / 2 := by
  rw [gridNode1D_succ]; simp only [leftHat1D_def, gridNode1D_succ]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) _,
    sub_self, add_sub_cancel_left, integral_id]; field_simp [hΔz]; ring

private lemma integral_rightHat1D (k : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0) :
    ∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1), rightHat1D k z₀ Δz z = Δz / 2 := by
  rw [gridNode1D_succ]; simp only [rightHat1D_def]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) _,
    sub_self, add_sub_cancel_left, integral_id]; field_simp [hΔz]; ring

private lemma integral_hat_combo (k : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0) (a b c d : ℝ) :
    ∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
      (a * leftHat1D k z₀ Δz z + b * rightHat1D k z₀ Δz z) *
        (c * leftHat1D k z₀ Δz z + d * rightHat1D k z₀ Δz z) =
      Δz * (a * c / 3 + (a * d + b * c) / 6 + b * d / 3) := by
  have iLL : ∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
      leftHat1D k z₀ Δz z * leftHat1D k z₀ Δz z = Δz / 3 := by
    rw [gridNode1D_succ, show (fun z ↦ leftHat1D k z₀ Δz z * leftHat1D k z₀ Δz z) =
        fun z ↦ (gridNode1D z₀ Δz k + Δz - z) ^ 2 / Δz ^ 2 by
      ext z; simp only [leftHat1D_def, gridNode1D_succ]; ring,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) _,
      sub_self, add_sub_cancel_left, integral_pow]; field_simp [hΔz]; ring
  have iRR : ∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
      rightHat1D k z₀ Δz z * rightHat1D k z₀ Δz z = Δz / 3 := by
    rw [gridNode1D_succ, show (fun z ↦ rightHat1D k z₀ Δz z * rightHat1D k z₀ Δz z) =
        fun z ↦ (z - gridNode1D z₀ Δz k) ^ 2 / Δz ^ 2 by
      ext z; simp only [rightHat1D_def]; ring,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) _,
      sub_self, add_sub_cancel_left, integral_pow]; field_simp [hΔz]; ring
  have iLR : ∫ z in gridNode1D z₀ Δz k..gridNode1D z₀ Δz (k + 1),
      leftHat1D k z₀ Δz z * rightHat1D k z₀ Δz z = Δz / 6 := by
    have hc1 : Continuous fun u : ℝ ↦ Δz * u := by fun_prop
    have hc2 : Continuous fun u : ℝ ↦ u ^ 2 := by fun_prop
    rw [gridNode1D_succ, show (fun z ↦ leftHat1D k z₀ Δz z * rightHat1D k z₀ Δz z) =
        fun z ↦ (Δz * (z - gridNode1D z₀ Δz k) - (z - gridNode1D z₀ Δz k) ^ 2) / Δz ^ 2 by
      ext z; simp only [leftHat1D_def, rightHat1D_def, gridNode1D_succ]; ring,
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun u ↦ Δz * u - u ^ 2) _,
      sub_self, add_sub_cancel_left,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]; field_simp [hΔz]; ring
  have hL : Continuous (leftHat1D k z₀ Δz) := by unfold leftHat1D; fun_prop
  have hR : Continuous (rightHat1D k z₀ Δz) := by unfold rightHat1D; fun_prop
  let f₁ : ℝ → ℝ := fun z ↦ (a * c) * (leftHat1D k z₀ Δz z * leftHat1D k z₀ Δz z)
  let f₂ : ℝ → ℝ := fun z ↦ (a * d + b * c) * (leftHat1D k z₀ Δz z * rightHat1D k z₀ Δz z)
  let f₃ : ℝ → ℝ := fun z ↦ (b * d) * (rightHat1D k z₀ Δz z * rightHat1D k z₀ Δz z)
  have i₁ : IntervalIntegrable f₁ volume (gridNode1D z₀ Δz k) (gridNode1D z₀ Δz (k + 1)) :=
    (continuous_const.mul (hL.mul hL)).intervalIntegrable _ _
  have i₂ : IntervalIntegrable f₂ volume (gridNode1D z₀ Δz k) (gridNode1D z₀ Δz (k + 1)) :=
    (continuous_const.mul (hL.mul hR)).intervalIntegrable _ _
  have i₃ : IntervalIntegrable f₃ volume (gridNode1D z₀ Δz k) (gridNode1D z₀ Δz (k + 1)) :=
    (continuous_const.mul (hR.mul hR)).intervalIntegrable _ _
  rw [show (fun z ↦ (a * leftHat1D k z₀ Δz z + b * rightHat1D k z₀ Δz z) *
      (c * leftHat1D k z₀ Δz z + d * rightHat1D k z₀ Δz z)) = fun z ↦ f₁ z + f₂ z + f₃ z by
    ext z; dsimp [f₁, f₂, f₃]; ring,
    intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂]
  dsimp [f₁, f₂, f₃]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, iLL, iLR, iRR]; ring

private lemma cellHat1D_castSucc_eq {m : ℕ} (i : Fin m) (z₀ Δz z : ℝ) :
    cellHat1D i.castSucc i z₀ Δz z = rightHat1D i.1 z₀ Δz z := by
  simp [cellHat1D_def, rightHat1D_def]

private lemma cellHat1D_succ_eq {m : ℕ} (i : Fin m) (z₀ Δz z : ℝ) :
    cellHat1D i.succ i z₀ Δz z = leftHat1D (i.1 + 1) z₀ Δz z := by
  simp [cellHat1D_def, leftHat1D_def]

/-- Exact 1D `P_1` convection matrix assembly via cell-by-cell interval integration:
`∑ k, ∫ φ_j'(z) φ_i(z) dz = p1Convection1D m i j`. -/
theorem sum_integral_cellHatDeriv1D_mul_cellHat1D (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (i j : Fin m) :
    ∑ k : Fin (m + 1), ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        cellHatDeriv1D k j Δz * cellHat1D k i z₀ Δz z =
      p1Convection1D m i j := by
  rw [sum_fin_succ_eq_pair i _ fun k h1 h2 ↦ by
    have h0 : ∀ z, cellHatDeriv1D k j Δz * cellHat1D k i z₀ Δz z = 0 := fun z ↦ by
      simp [cellHat1D_def, h1, h2]
    simp_rw [h0, intervalIntegral.integral_zero]]
  simp_rw [intervalIntegral.integral_const_mul, cellHat1D_castSucc_eq, cellHat1D_succ_eq,
    Fin.val_castSucc, Fin.val_succ, integral_rightHat1D _ z₀ hΔz, integral_leftHat1D _ z₀ hΔz,
    cellHatDeriv1D_def, Fin.val_castSucc, Fin.val_succ, p1Convection1D_apply]
  by_cases hij1 : j.1 + 1 = i.1
  · simp [hij1, show j.1 ≠ i.1 by omega, show j.1 ≠ i.1 + 1 by omega]; field_simp [hΔz]
  · by_cases hij2 : i.1 + 1 = j.1
    · have h1 : j.1 ≠ i.1 := by omega
      have h3 : j.1 = i.1 + 1 := hij2.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hij1 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hij1 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij2))]
      field_simp [hΔz]; norm_num
    · by_cases hij : j.1 = i.1
      · simp [hij]
      · simp [hij, hij1, hij2, show j.1 ≠ i.1 + 1 from fun h ↦ hij2 h.symm]

/-- **1D `P_1` weak-form LHS assembly for an arbitrary nodal sequence**:
scaling `∫ A_h' φ_i' + μ σ u_z ∫ A_h' φ_i` by `Δz` yields
`(-1 - Pe) * A_seq i + 2 * A_seq (i + 1) + (-1 + Pe) * A_seq (i + 2)`. -/
theorem weakForm1DLhs_seq (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (A_seq : ℕ → ℝ) (i : Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    Δz * ((∑ k : Fin (m + 1),
        ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          p1CellInterpDeriv1D A_seq k.1 Δz * cellHatDeriv1D k i Δz) +
      μ * σ * u_z * (∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          p1CellInterpDeriv1D A_seq k.1 Δz * cellHat1D k i z₀ Δz z)) =
      (-1 - Pe) * A_seq i.1 + 2 * A_seq (i.1 + 1) + (-1 + Pe) * A_seq (i.1 + 2) := by
  intro Pe
  have hstiff : Δz * (∑ k : Fin (m + 1),
      ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        p1CellInterpDeriv1D A_seq k.1 Δz * cellHatDeriv1D k i Δz) =
      -A_seq i.1 + 2 * A_seq (i.1 + 1) - A_seq (i.1 + 2) := by
    rw [sum_fin_succ_eq_pair i _ fun k h1 h2 ↦ by
      have h0 : cellHatDeriv1D k i Δz = 0 := by simp [cellHatDeriv1D_def, h1, h2]
      simp [h0]]
    simp_rw [intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self,
      cellHatDeriv1D_def, Fin.val_castSucc, Fin.val_succ, p1CellInterpDeriv1D_apply]
    simp; field_simp [hΔz]; ring
  have hconv : Δz * (∑ k : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        p1CellInterpDeriv1D A_seq k.1 Δz * cellHat1D k i z₀ Δz z) =
      Δz * (A_seq (i.1 + 2) - A_seq i.1) / 2 := by
    rw [sum_fin_succ_eq_pair i _ fun k h1 h2 ↦ by
      have h0 : ∀ z, p1CellInterpDeriv1D A_seq k.1 Δz * cellHat1D k i z₀ Δz z = 0 := fun z ↦ by
        simp [cellHat1D_def, h1, h2]
      simp_rw [h0, intervalIntegral.integral_zero]]
    simp_rw [intervalIntegral.integral_const_mul, cellHat1D_castSucc_eq, cellHat1D_succ_eq,
      Fin.val_castSucc, Fin.val_succ, integral_rightHat1D _ z₀ hΔz, integral_leftHat1D _ z₀ hΔz,
      p1CellInterpDeriv1D_apply]
    field_simp [hΔz]; ring
  rw [mul_add, hstiff, show Δz * (μ * σ * u_z * (∑ k : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        p1CellInterpDeriv1D A_seq k.1 Δz * cellHat1D k i z₀ Δz z)) =
      μ * σ * u_z * (Δz * (∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          p1CellInterpDeriv1D A_seq k.1 Δz * cellHat1D k i z₀ Δz z)) by ring, hconv]
  dsimp [Pe]; rw [pecletNumber_def]; ring

/-- **1D `P_1` weak-form LHS assembly for interior trial vectors** with zero boundary extension
`extNodal A_int`. -/
theorem weakForm1DLhs_interior (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (A_int : Fin m → ℝ) (i : Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    Δz * ((∑ k : Fin (m + 1),
        ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHatDeriv1D k i Δz) +
      μ * σ * u_z * (∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHat1D k i z₀ Δz z)) =
      (-1 - Pe) * extNodal A_int i.1 + 2 * extNodal A_int (i.1 + 1) +
        (-1 + Pe) * extNodal A_int (i.1 + 2) := by
  simp_rw [sum_mul_cellHatDeriv1D_eq_p1CellInterpDeriv1D]
  exact weakForm1DLhs_seq m z₀ hΔz μ σ u_z (extNodal A_int) i

private lemma sum_integral_sum_mul_cellHat1D {m : ℕ} (z₀ Δz : ℝ) (u : Fin m → ℝ)
    (f : Fin (m + 1) → Fin m → ℝ → ℝ)
    (hf : ∀ k j, Continuous (fun z ↦ u j * f k j z)) (i : Fin m) :
    ∑ k : Fin (m + 1), ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        (∑ j : Fin m, u j * f k j z) * cellHat1D k i z₀ Δz z =
      ∑ j : Fin m, u j * ∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          f k j z * cellHat1D k i z₀ Δz z := by
  have hswap : ∀ k : Fin (m + 1),
      (∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        (∑ j : Fin m, u j * f k j z) * cellHat1D k i z₀ Δz z) =
        ∑ j : Fin m, u j * ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          f k j z * cellHat1D k i z₀ Δz z := fun k ↦ by
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun z ↦ u j * f k j z * cellHat1D k i z₀ Δz z)
          volume (gridNode1D z₀ Δz k.1) (gridNode1D z₀ Δz (k.1 + 1)) := fun j _ ↦
      ((hf k j).mul (continuous_cellHat1D k i z₀ Δz)).intervalIntegrable _ _
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hswap k, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]

/-- Matrix-vector equivalence for the interior 1D `P_1` weak-form LHS: the cell-by-cell
convection-diffusion assembly equals `Δz * (p1Stiffness1D *ᵥ A_int + μ σ u_z * C *ᵥ A_int)`. -/
theorem weakForm1DLhs_interior_eq_matrix (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (A_int : Fin m → ℝ) (i : Fin m) :
    Δz * ((∑ k : Fin (m + 1),
        ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHatDeriv1D k i Δz) +
      μ * σ * u_z * (∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHat1D k i z₀ Δz z)) =
      Δz * ((p1Stiffness1D m Δz *ᵥ A_int) i +
        μ * σ * u_z * (p1Convection1D m *ᵥ A_int) i) := by
  have hstiff : (∑ k : Fin (m + 1),
      ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHatDeriv1D k i Δz) =
      (p1Stiffness1D m Δz *ᵥ A_int) i := by
    simp_rw [Finset.sum_mul, intervalIntegral.integral_const, smul_eq_mul,
      gridNode1D_sub_self, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmat := sum_integral_cellHatDeriv1D_mul m z₀ Δz i j
    simp_rw [intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self] at hmat
    have hterm : ∀ k : Fin (m + 1),
        Δz * (A_int j * cellHatDeriv1D k j Δz * cellHatDeriv1D k i Δz) =
          A_int j * (Δz * (cellHatDeriv1D k i Δz * cellHatDeriv1D k j Δz)) := fun _ ↦ by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hmat, mul_comm (p1Stiffness1D m Δz i j) (A_int j)]
  have hconv : (∑ k : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHat1D k i z₀ Δz z) =
      (p1Convection1D m *ᵥ A_int) i := by
    rw [sum_integral_sum_mul_cellHat1D z₀ Δz A_int (fun k j _ ↦ cellHatDeriv1D k j Δz)
      (fun _ _ ↦ continuous_const) i]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_integral_cellHatDeriv1D_mul_cellHat1D m z₀ hΔz i j,
      mul_comm (p1Convection1D m i j) (A_int j)]
  rw [hstiff, hconv]

/-- **Standard Galerkin 1D weak-form RHS assembly**:
integrating `B_h` against `φ_i` yields
`2 * Pe * Δz * ((B_ext i + 4 * B_ext (i + 1) + B_ext (i + 2)) / 6)`. -/
theorem galerkinWeakForm1DRhs (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (B_ext : ℕ → ℝ) (i : Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    2 * Pe * Δz * (1 / Δz) * (∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          p1CellInterp1D B_ext k.1 z₀ Δz z * cellHat1D k i z₀ Δz z) =
      2 * Pe * Δz * ((B_ext i.1 + 4 * B_ext (i.1 + 1) + B_ext (i.1 + 2)) / 6) := by
  intro Pe
  rw [sum_fin_succ_eq_pair i _ fun k h1 h2 ↦ by
    have h0 : ∀ z, p1CellInterp1D B_ext k.1 z₀ Δz z * cellHat1D k i z₀ Δz z = 0 := fun z ↦ by
      simp [cellHat1D_def, h1, h2]
    simp_rw [h0, intervalIntegral.integral_zero]]
  simp_rw [cellHat1D_castSucc_eq, cellHat1D_succ_eq, Fin.val_castSucc, Fin.val_succ,
    p1CellInterp1D_apply]
  have hL : (∫ z in gridNode1D z₀ Δz i.1..gridNode1D z₀ Δz (i.1 + 1),
      (B_ext i.1 * leftHat1D i.1 z₀ Δz z + B_ext (i.1 + 1) * rightHat1D i.1 z₀ Δz z) *
        rightHat1D i.1 z₀ Δz z) = Δz * (B_ext i.1 / 6 + B_ext (i.1 + 1) / 3) := by
    simpa using (integral_hat_combo i.1 z₀ hΔz (B_ext i.1) (B_ext (i.1 + 1)) 0 1).trans (by ring)
  have hR : (∫ z in gridNode1D z₀ Δz (i.1 + 1)..gridNode1D z₀ Δz (i.1 + 1 + 1),
      (B_ext (i.1 + 1) * leftHat1D (i.1 + 1) z₀ Δz z +
          B_ext (i.1 + 1 + 1) * rightHat1D (i.1 + 1) z₀ Δz z) *
        leftHat1D (i.1 + 1) z₀ Δz z) = Δz * (B_ext (i.1 + 1) / 3 + B_ext (i.1 + 2) / 6) := by
    simpa using (integral_hat_combo (i.1 + 1) z₀ hΔz
      (B_ext (i.1 + 1)) (B_ext (i.1 + 1 + 1)) 1 0).trans (by ring)
  rw [hL, hR]; field_simp [hΔz]; ring

/-- Matrix-vector equivalence for the interior Galerkin 1D mass RHS using
`Matrix.sum_integral_cellHat1D_mul`. -/
theorem galerkinMass1D_interior_eq_matrix (m : ℕ) (z₀ Δz : ℝ) (B_int : Fin m → ℝ) (i : Fin m) :
    ∑ k : Fin (m + 1), ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        (∑ j : Fin m, B_int j * cellHat1D k j z₀ Δz z) * cellHat1D k i z₀ Δz z =
      (p1Mass1D m Δz *ᵥ B_int) i := by
  rw [sum_integral_sum_mul_cellHat1D z₀ Δz B_int (fun k j z ↦ cellHat1D k j z₀ Δz z)
    (fun k j ↦ continuous_const.mul (continuous_cellHat1D k j z₀ Δz)) i]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : ∀ k : Fin (m + 1),
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        cellHat1D k j z₀ Δz z * cellHat1D k i z₀ Δz z =
      ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
        cellHat1D k i z₀ Δz z * cellHat1D k j z₀ Δz z := fun _ ↦ by congr 1; ext; ring
  simp_rw [hcomm, sum_integral_cellHat1D_mul m z₀ Δz i j, mul_comm (p1Mass1D m Δz i j) (B_int j)]

/-- **Proposed elemental-average 1D weak-form RHS assembly**:
replacing the applied magnetic field on cell `k` by `elementalAvg1D B_ext k` yields
`2 * Pe * Δz * ((B_ext i + 2 * B_ext (i + 1) + B_ext (i + 2)) / 4)`. -/
theorem proposedWeakForm1DRhs (m : ℕ) (z₀ : ℝ) {Δz : ℝ} (hΔz : Δz ≠ 0)
    (μ σ u_z : ℝ) (B_ext : ℕ → ℝ) (i : Fin m) :
    let Pe := pecletNumber μ σ u_z Δz
    μ * σ * u_z * Δz * (∑ k : Fin (m + 1),
        ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
          elementalAvg1D B_ext k.1 * cellHat1D k i z₀ Δz z) =
      2 * Pe * Δz * ((B_ext i.1 + 2 * B_ext (i.1 + 1) + B_ext (i.1 + 2)) / 4) := by
  intro Pe
  rw [sum_fin_succ_eq_pair i _ fun k h1 h2 ↦ by
    have h0 : ∀ z, elementalAvg1D B_ext k.1 * cellHat1D k i z₀ Δz z = 0 := fun z ↦ by
      simp [cellHat1D_def, h1, h2]
    simp_rw [h0, intervalIntegral.integral_zero]]
  simp_rw [intervalIntegral.integral_const_mul, cellHat1D_castSucc_eq, cellHat1D_succ_eq,
    Fin.val_castSucc, Fin.val_succ, integral_rightHat1D _ z₀ hΔz, integral_leftHat1D _ z₀ hΔz,
    elementalAvg1D_apply]
  dsimp [Pe]; rw [pecletNumber_def]; ring

end WeakForm1D

/-! ### 2. General Weighted Average Characterization -/

section WeightedAverage

/-- General three-point weighted nodal flux average
`(α * b₀ + β * b₁ + γ * b₂) / (α + β + γ)`. -/
noncomputable def generalWeightedAvg (α β γ b₀ b₁ b₂ : ℝ) : ℝ :=
  (α * b₀ + β * b₁ + γ * b₂) / (α + β + γ)
theorem generalWeightedAvg_def (α β γ b₀ b₁ b₂ : ℝ) :
    generalWeightedAvg α β γ b₀ b₁ b₂ = (α * b₀ + β * b₁ + γ * b₂) / (α + β + γ) := rfl

/-- Constant-sequence identity for `generalWeightedAvg` when weights have nonzero sum. -/
theorem generalWeightedAvg_const {α β γ : ℝ} (hsum : α + β + γ ≠ 0) (b : ℝ) :
    generalWeightedAvg α β γ b b b = b := by
  rw [generalWeightedAvg_def]; field_simp [hsum]

/-- Characteristic Z-transform numerator polynomial `γ X² + β X + α` for `(α, β, γ)`. -/
noncomputable def weightedAvgPoly (α β γ : ℝ) : Polynomial ℝ := C γ * X ^ 2 + C β * X + C α
theorem weightedAvgPoly_def (α β γ : ℝ) :
    weightedAvgPoly α β γ = C γ * X ^ 2 + C β * X + C α := rfl

@[simp, grind =] theorem weightedAvgPoly_eval (α β γ z : ℝ) :
    (weightedAvgPoly α β γ).eval z = γ * z ^ 2 + β * z + α := by simp [weightedAvgPoly_def]

/-- **Exact characterization of the proposed 1D three-point weighting**:
`α ≠ 0`, `α = γ`, and `IsRoot (weightedAvgPoly α β γ) (-1)` uniquely force `β = 2 * α` and
`γ = α`, giving `C α * (X + 1) ^ 2` and `((b₀ + b₁) / 2 + (b₁ + b₂) / 2) / 2`. -/
theorem weightedAvg_characterization {α β γ : ℝ} (hα : α ≠ 0) (hsym : α = γ)
    (hroot : (weightedAvgPoly α β γ).IsRoot (-1)) :
    β = 2 * α ∧ γ = α ∧ α + β + γ ≠ 0 ∧ weightedAvgPoly α β γ = C α * (X + 1) ^ 2 ∧
      (∀ b₀ b₁ b₂ : ℝ, generalWeightedAvg α β γ b₀ b₁ b₂ = (b₀ + 2 * b₁ + b₂) / 4) ∧
      (∀ b₀ b₁ b₂ : ℝ,
        (b₀ + 2 * b₁ + b₂) / 4 = ((b₀ + b₁) / 2 + (b₁ + b₂) / 2) / 2) := by
  have hev : γ * (-1 : ℝ) ^ 2 + β * (-1) + α = 0 := by
    simpa [IsRoot, weightedAvgPoly_eval] using hroot
  have hβ : β = 2 * α := by linarith
  have hγ : γ = α := hsym.symm
  have hsum : α + β + γ ≠ 0 := fun h ↦ hα (by linarith)
  refine ⟨hβ, hγ, hsum, ?_, ?_, fun _ _ _ ↦ by ring⟩
  · rw [weightedAvgPoly_def, hβ, hγ]; simp only [map_mul, map_ofNat]; ring
  · intro b₀ b₁ b₂; rw [generalWeightedAvg_def, hβ, hγ]; field_simp [hα]; ring

end WeightedAverage

/-! ### 3. 1D Z-Transform Transfer Functions, Pole-Zero Cancellation, and Pole Signs -/

section ZTransform1DSchemes

/-- Bilateral 1D LHS convection-diffusion stencil with `(-1 - Pe)` at `-1`, `2` at `0`,
and `(-1 + Pe)` at `1`. -/
noncomputable def convDiffLhsStencil (Pe : ℝ) : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) ((-1 - Pe : ℝ) : ℂ) + Finsupp.single (0 : ℤ) (2 : ℂ) +
    Finsupp.single (1 : ℤ) ((-1 + Pe : ℝ) : ℂ)
theorem convDiffLhsStencil_def (Pe : ℝ) : convDiffLhsStencil Pe =
    Finsupp.single (-1 : ℤ) ((-1 - Pe : ℝ) : ℂ) + Finsupp.single (0 : ℤ) (2 : ℂ) +
      Finsupp.single (1 : ℤ) ((-1 + Pe : ℝ) : ℂ) := rfl

/-- Bilateral 1D Galerkin RHS stencil `(2 * Pe * Δz / 6) * (1, 4, 1)`. -/
noncomputable def galerkinRhsStencil1D (Pe Δz : ℝ) : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) ((2 * Pe * Δz / 6 : ℝ) : ℂ) +
    Finsupp.single (0 : ℤ) ((4 * (2 * Pe * Δz / 6) : ℝ) : ℂ) +
    Finsupp.single (1 : ℤ) ((2 * Pe * Δz / 6 : ℝ) : ℂ)
theorem galerkinRhsStencil1D_def (Pe Δz : ℝ) : galerkinRhsStencil1D Pe Δz =
    Finsupp.single (-1 : ℤ) ((2 * Pe * Δz / 6 : ℝ) : ℂ) +
      Finsupp.single (0 : ℤ) ((4 * (2 * Pe * Δz / 6) : ℝ) : ℂ) +
      Finsupp.single (1 : ℤ) ((2 * Pe * Δz / 6 : ℝ) : ℂ) := rfl

/-- Bilateral 1D proposed elemental-average RHS stencil `(2 * Pe * Δz / 4) * (1, 2, 1)`. -/
noncomputable def proposedRhsStencil1D (Pe Δz : ℝ) : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ) ((2 * Pe * Δz / 4 : ℝ) : ℂ) +
    Finsupp.single (0 : ℤ) ((2 * (2 * Pe * Δz / 4) : ℝ) : ℂ) +
    Finsupp.single (1 : ℤ) ((2 * Pe * Δz / 4 : ℝ) : ℂ)
theorem proposedRhsStencil1D_def (Pe Δz : ℝ) : proposedRhsStencil1D Pe Δz =
    Finsupp.single (-1 : ℤ) ((2 * Pe * Δz / 4 : ℝ) : ℂ) +
      Finsupp.single (0 : ℤ) ((2 * (2 * Pe * Δz / 4) : ℝ) : ℂ) +
      Finsupp.single (1 : ℤ) ((2 * Pe * Δz / 4 : ℝ) : ℂ) := rfl

private lemma stencilApply1D_three (a_m1 a_0 a_1 : ℂ) (X : ℤ → ℂ) (n : ℤ) :
    stencilApply1D
        (Finsupp.single (-1 : ℤ) a_m1 + Finsupp.single (0 : ℤ) a_0 + Finsupp.single (1 : ℤ) a_1)
        X n = a_m1 * X (n - 1) + a_0 * X n + a_1 * X (n + 1) := by
  rw [stencilApply1D_add_coeff, Pi.add_apply, stencilApply1D_add_coeff, Pi.add_apply,
    stencilApply1D_single, stencilApply1D_single, stencilApply1D_single,
    show n + (-1 : ℤ) = n - 1 by omega, add_zero]

/-- Explicit 3-point evaluation of `stencilApply1D (convDiffLhsStencil Pe)`. -/
theorem stencilApply1D_convDiffLhsStencil (Pe : ℝ) (A : ℤ → ℂ) (n : ℤ) :
    stencilApply1D (convDiffLhsStencil Pe) A n =
      ((-1 - Pe : ℝ) : ℂ) * A (n - 1) + 2 * A n + ((-1 + Pe : ℝ) : ℂ) * A (n + 1) :=
  stencilApply1D_three _ _ _ A n

/-- Explicit 3-point evaluation of `stencilApply1D (galerkinRhsStencil1D Pe Δz)`. -/
theorem stencilApply1D_galerkinRhsStencil1D (Pe Δz : ℝ) (B : ℤ → ℂ) (n : ℤ) :
    stencilApply1D (galerkinRhsStencil1D Pe Δz) B n =
      ((2 * Pe * Δz : ℝ) : ℂ) * ((B (n - 1) + 4 * B n + B (n + 1)) / 6) := by
  rw [galerkinRhsStencil1D_def, stencilApply1D_three]; push_cast; ring

/-- Explicit 3-point evaluation of `stencilApply1D (proposedRhsStencil1D Pe Δz)`. -/
theorem stencilApply1D_proposedRhsStencil1D (Pe Δz : ℝ) (B : ℤ → ℂ) (n : ℤ) :
    stencilApply1D (proposedRhsStencil1D Pe Δz) B n =
      ((2 * Pe * Δz : ℝ) : ℂ) * ((B (n - 1) + 2 * B n + B (n + 1)) / 4) := by
  rw [proposedRhsStencil1D_def, stencilApply1D_three]; push_cast; ring

private lemma symbol_three (a_m1 a_0 a_1 : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∑ k ∈ (Finsupp.single (-1 : ℤ) a_m1 + Finsupp.single (0 : ℤ) a_0 +
        Finsupp.single (1 : ℤ) a_1).support,
      (Finsupp.single (-1 : ℤ) a_m1 + Finsupp.single (0 : ℤ) a_0 +
        Finsupp.single (1 : ℤ) a_1) k * z ^ k = z⁻¹ * (a_1 * z ^ 2 + a_0 * z + a_m1) := by
  let c := Finsupp.single (-1 : ℤ) a_m1 + Finsupp.single (0 : ℤ) a_0 + Finsupp.single (1 : ℤ) a_1
  change c.sum (fun k v ↦ v * z ^ k) = _
  dsimp [c]
  rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (zero_mul _), _root_.zpow_neg_one, zpow_zero, zpow_one]
  field_simp [hz]; ring

private lemma neg_one_add_pe_ne_zero {Pe : ℝ} (hPe : Pe ≠ 1) : (-1 + (Pe : ℂ)) ≠ 0 := by
  intro h; apply hPe; have hreal : (-1 : ℝ) + Pe = 0 := by exact_mod_cast h
  linarith

/-- Exact factorization of the normalized 1D convection-diffusion characteristic polynomial:
`Z² + (2 / (-1 + Pe)) Z + (-1 - Pe) / (-1 + Pe) = (Z - 1)(Z - (-1 - Pe) / (-1 + Pe))`. -/
theorem convDiffLhs_poly_factor {Pe : ℝ} (hPe : Pe ≠ 1) (z : ℂ) :
    z ^ 2 + (2 / (-1 + (Pe : ℂ))) * z + (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)) =
      (z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))) := by
  have hne := neg_one_add_pe_ne_zero hPe
  field_simp [hne]; ring

private lemma convDiffLhs_symbol_eq {Pe : ℝ} (hPe : Pe ≠ 1) {z : ℂ} (hz0 : z ≠ 0) :
    ∑ k ∈ (convDiffLhsStencil Pe).support, (convDiffLhsStencil Pe) k * z ^ k =
      z⁻¹ * (-1 + (Pe : ℂ)) * ((z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))) := by
  rw [convDiffLhsStencil_def, symbol_three _ _ _ hz0, ← convDiffLhs_poly_factor hPe z]
  have hne := neg_one_add_pe_ne_zero hPe
  push_cast; field_simp [hz0, hne]

private lemma convDiffLhs_symbol_ne_zero {Pe : ℝ} (hPe : Pe ≠ 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) (hzp : z ≠ (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))) :
    ∑ k ∈ (convDiffLhsStencil Pe).support, (convDiffLhsStencil Pe) k * z ^ k ≠ 0 := by
  rw [convDiffLhs_symbol_eq hPe hz0]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hz0) (neg_one_add_pe_ne_zero hPe))
    (mul_ne_zero (sub_ne_zero.mpr hz1) (sub_ne_zero.mpr hzp))

/-- **1D Galerkin FEM transfer function theorem**: for `Pe ≠ 1` and nonzero `z` distinct from
`1` and `(-1 - Pe) / (-1 + Pe)`, if `A` and `B` are Z-transform summable at `z`,
`zTransform1D B z ≠ 0`, and `stencilApply1D (convDiffLhsStencil Pe) A` equals
`stencilApply1D (galerkinRhsStencil1D Pe Δz) B`, then `zTransform1D A z / zTransform1D B z` equals
`((2 * Pe * Δz) / (6 * (-1 + Pe))) * ((z ^ 2 + 4 * z + 1) / (z ^ 2 + (2 / (-1 + Pe)) * z +
(-1 - Pe) / (-1 + Pe)))`. -/
theorem galerkin_zTransform1D_transfer {Pe : ℝ} (hPe : Pe ≠ 1) (Δz : ℝ) {A B : ℤ → ℂ} {z : ℂ}
    (hab : stencilApply1D (convDiffLhsStencil Pe) A =
      stencilApply1D (galerkinRhsStencil1D Pe Δz) B)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzp : z ≠ (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))
    (hA : zTransform1DSummable A z) (hB : zTransform1DSummable B z)
    (hBz : zTransform1D B z ≠ 0) :
    zTransform1D A z / zTransform1D B z =
      ((2 * (Pe : ℂ) * (Δz : ℂ)) / (6 * (-1 + (Pe : ℂ)))) *
        ((z ^ 2 + 4 * z + 1) /
          (z ^ 2 + (2 / (-1 + (Pe : ℂ))) * z + (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))) := by
  have hsym := convDiffLhs_symbol_ne_zero hPe hz0 hz1 hzp
  rw [zTransform1D_div_eq_of_stencilApply1D_eq hab hz0 hA hB hBz hsym,
    convDiffLhs_symbol_eq hPe hz0, galerkinRhsStencil1D_def, symbol_three _ _ _ hz0,
    convDiffLhs_poly_factor hPe z]
  have hne := neg_one_add_pe_ne_zero hPe
  have hden : (z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz1) (sub_ne_zero.mpr hzp)
  push_cast; field_simp [hz0, hne, hden]

/-- Exact real roots of `Z² + 4Z + 1 = 0`: `Z = -2 + √3` and `Z = -2 - √3`. -/
theorem galerkinNumPoly1D_roots_iff (r : ℝ) :
    r ^ 2 + 4 * r + 1 = 0 ↔ r = -2 + Real.sqrt 3 ∨ r = -2 - Real.sqrt 3 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : r ^ 2 + 4 * r + 1 = (r - (-2 + Real.sqrt 3)) * (r - (-2 - Real.sqrt 3)) := by
    linear_combination hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Complex factorization of `z² + 4z + 1` in terms of `-2 ± √3`. -/
theorem galerkinNumPoly1D_factor (z : ℂ) :
    z ^ 2 + 4 * z + 1 =
      (z - ((-2 + Real.sqrt 3 : ℝ) : ℂ)) * (z - ((-2 - Real.sqrt 3 : ℝ) : ℂ)) := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  push_cast; linear_combination hsq

/-- Sharp numerical enclosures for the quadratic numerator roots `-2 ± √3`. -/
theorem galerkinNumPoly1D_root_bounds :
    (-0.27 < -2 + Real.sqrt 3 ∧ -2 + Real.sqrt 3 < -0.267) ∧
      (-3.733 < -2 - Real.sqrt 3 ∧ -2 - Real.sqrt 3 < -3.73) := by
  have h1 : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < (1.733 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Proposed 1D rational transfer function theorem**: ratio `Z(A) / Z(B)` induced by the
1D proposed `(1, 2, 1) / 4` midpoint averaging difference equation. -/
theorem proposed_zTransform1D_transfer {Pe : ℝ} (hPe : Pe ≠ 1) (Δz : ℝ) {A B : ℤ → ℂ} {z : ℂ}
    (hab : stencilApply1D (convDiffLhsStencil Pe) A =
      stencilApply1D (proposedRhsStencil1D Pe Δz) B)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzp : z ≠ (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))
    (hA : zTransform1DSummable A z) (hB : zTransform1DSummable B z)
    (hBz : zTransform1D B z ≠ 0) :
    zTransform1D A z / zTransform1D B z =
      ((2 * (Pe : ℂ) * (Δz : ℂ)) / (4 * (-1 + (Pe : ℂ)))) *
        ((z + 1) ^ 2 / ((z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))))) := by
  have hsym := convDiffLhs_symbol_ne_zero hPe hz0 hz1 hzp
  rw [zTransform1D_div_eq_of_stencilApply1D_eq hab hz0 hA hB hBz hsym,
    convDiffLhs_symbol_eq hPe hz0, proposedRhsStencil1D_def, symbol_three _ _ _ hz0]
  have hne := neg_one_add_pe_ne_zero hPe
  have hden : (z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz1) (sub_ne_zero.mpr hzp)
  push_cast; field_simp [hz0, hne, hden]; ring

private lemma tendsto_neg_inv_atTop :
    Tendsto (fun Pe : ℝ ↦ -(1 : ℝ) / Pe) atTop (𝓝 0) := by
  simpa [neg_div] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg

private lemma tendsto_pole1D_real_atTop :
    Tendsto (fun Pe : ℝ ↦ (-1 - Pe) / (-1 + Pe)) atTop (𝓝 (-1)) := by
  have hlim : Tendsto (fun Pe : ℝ ↦ (-(1 : ℝ) / Pe - 1) / (-(1 : ℝ) / Pe + 1))
      atTop (𝓝 ((0 - 1) / (0 + 1))) :=
    (tendsto_neg_inv_atTop.sub_const 1).div (tendsto_neg_inv_atTop.add_const 1) (by norm_num)
  rw [show ((0 : ℝ) - 1) / (0 + 1) = -1 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Pe hPe
  field_simp [show Pe ≠ 0 by linarith, show (-1 : ℝ) + Pe ≠ 0 by linarith]

private lemma tendsto_transfer1D_core {z : ℂ} (hz1 : z ≠ 1) (hzm1 : z ≠ -1) (c num : ℂ) :
    Tendsto (fun Pe : ℝ ↦
        (c * ((Pe : ℂ) / (-1 + (Pe : ℂ)))) *
          (num / ((z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))))))
      atTop (𝓝 (c * (num / ((z - 1) * (z + 1))))) := by
  have hpr : Tendsto (fun Pe : ℝ ↦ (Pe : ℂ) / (-1 + (Pe : ℂ))) atTop (𝓝 1) := by
    have hlim : Tendsto (fun Pe : ℝ ↦ (1 : ℝ) / (-(1 : ℝ) / Pe + 1))
        atTop (𝓝 ((1 : ℝ) / (0 + 1))) :=
      tendsto_const_nhds.div (tendsto_neg_inv_atTop.add_const 1) (by norm_num)
    rw [show (1 : ℝ) / (0 + 1) = 1 by norm_num] at hlim
    have hreal : Tendsto (fun Pe : ℝ ↦ Pe / (-1 + Pe)) atTop (𝓝 1) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Pe hPe
      field_simp [show Pe ≠ 0 by linarith, show (-1 : ℝ) + Pe ≠ 0 by linarith]
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hpole : Tendsto (fun Pe : ℝ ↦ (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))) atTop (𝓝 (-1)) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_pole1D_real_atTop
  have hden : Tendsto (fun Pe : ℝ ↦ (z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))))
      atTop (𝓝 ((z - 1) * (z - (-1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hpole)
  have hden_ne : (z - 1) * (z - (-1 : ℂ)) ≠ 0 := by
    rw [sub_neg_eq_add]
    exact mul_ne_zero (sub_ne_zero.mpr hz1) (add_eq_zero_iff_eq_neg.not.mpr hzm1)
  have hprod := (tendsto_const_nhds (x := c)).mul hpr |>.mul
    ((tendsto_const_nhds (x := num)).div hden hden_ne)
  rwa [mul_one, sub_neg_eq_add] at hprod

/-- **GFEM `Pe → ∞` transfer limit**: retains the oscillatory `-1` pole in the limit
`(Δz / 3) * (z² + 4 z + 1) / ((z - 1) * (z + 1))` for `z ≠ 1, -1`. -/
theorem tendsto_galerkinTransfer1D_atTop {z : ℂ} (hz1 : z ≠ 1) (hzm1 : z ≠ -1) (Δz : ℝ) :
    Tendsto (fun Pe : ℝ ↦
        ((2 * (Pe : ℂ) * (Δz : ℂ) / (6 * (-1 + (Pe : ℂ)))) *
          ((z ^ 2 + 4 * z + 1) /
            ((z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))))))
      atTop (𝓝 (((Δz : ℂ) / 3) * ((z ^ 2 + 4 * z + 1) / ((z - 1) * (z + 1))))) := by
  refine (tendsto_transfer1D_core hz1 hzm1 ((Δz : ℂ) / 3) (z ^ 2 + 4 * z + 1)).congr fun Pe ↦ ?_
  by_cases h : (-1 + (Pe : ℂ)) = 0
  · simp [h]
  · field_simp [h]; ring

/-- **Proposed `Pe → ∞` pole-zero cancellation limit**:
for `z ≠ 1, -1`, `(z + 1)²` cancels the `-1` pole, leaving `(Δz / 2) * ((z + 1) / (z - 1))`. -/
theorem tendsto_proposedTransfer1D_atTop {z : ℂ} (hz1 : z ≠ 1) (hzm1 : z ≠ -1) (Δz : ℝ) :
    Tendsto (fun Pe : ℝ ↦
        ((2 * (Pe : ℂ) * (Δz : ℂ) / (4 * (-1 + (Pe : ℂ)))) *
          ((z + 1) ^ 2 / ((z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))))))
      atTop (𝓝 (((Δz : ℂ) / 2) * ((z + 1) / (z - 1)))) := by
  have hcore := tendsto_transfer1D_core hz1 hzm1 ((Δz : ℂ) / 2) ((z + 1) ^ 2)
  have hz_add1 : z + 1 ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr hzm1
  have hz_sub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [show ((Δz : ℂ) / 2) * ((z + 1) ^ 2 / ((z - 1) * (z + 1))) =
      ((Δz : ℂ) / 2) * ((z + 1) / (z - 1)) by field_simp [hz_sub1, hz_add1]] at hcore
  refine hcore.congr fun Pe ↦ ?_
  by_cases h : (-1 + (Pe : ℂ)) = 0
  · simp [h]
  · field_simp [h]; ring

/-- **Sub-unit Peclet pole non-oscillation theorem**:
for `0 ≤ Pe < 1`, `1 ≤ (-1 - Pe) / (-1 + Pe)` (positive real pole, no sign oscillation). -/
theorem pole1D_ge_one_of_nonneg_lt_one {Pe : ℝ} (h0 : 0 ≤ Pe) (h1 : Pe < 1) :
    1 ≤ (-1 - Pe) / (-1 + Pe) := by
  have hneg : (-1 : ℝ) + Pe < 0 := by linarith
  have hpos : 0 < 1 - Pe := by linarith
  rw [show (-1 - Pe) / (-1 + Pe) = (1 + Pe) / (1 - Pe) by
    field_simp [hneg.ne, hpos.ne']; ring, le_div_iff₀ hpos]
  linarith

/-- **Super-unit Peclet negative pole theorem**:
for `1 < Pe`, `(-1 - Pe) / (-1 + Pe) < -1`. -/
theorem pole1D_lt_neg_one_of_one_lt {Pe : ℝ} (h1 : 1 < Pe) :
    (-1 - Pe) / (-1 + Pe) < -1 := by
  rw [div_lt_iff₀ (show (0 : ℝ) < -1 + Pe by linarith)]; linarith

/-- As `Pe → ∞`, the characteristic pole `(-1 - Pe) / (-1 + Pe)` converges to `-1`. -/
theorem tendsto_pole1D_atTop :
    Tendsto (fun Pe : ℝ ↦ (-1 - Pe) / (-1 + Pe)) atTop (𝓝 (-1)) := tendsto_pole1D_real_atTop

end ZTransform1DSchemes

/-! ### 4. Concrete Nontrivial Witnesses -/

section ConcreteWitnesses

/-- **Concrete nontrivial 1D FEM assembly witness (`m = 2, Pe = 2, Δz = 1 / 4`)**:
with `μ = 4, σ = 2, u_z = 2` (`Pe = 2`) and quadratic `B_ext k = k²`,
`A_int = ![-3 / 14, 27 / 14]` solves the proposed weak-form integral equation for `i = 0, 1`,
while Galerkin RHS (`4 / 3`) strictly differs from proposed RHS (`3 / 2`) at `i = 0`. -/
theorem fem1D_assembly_concrete_witness :
    let m : ℕ := 2
    let z₀ : ℝ := 0
    let Δz : ℝ := 1 / 4
    let μ : ℝ := 4
    let σ : ℝ := 2
    let u_z : ℝ := 2
    let A_int : Fin m → ℝ := ![-3 / 14, 27 / 14]
    let B_ext : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    pecletNumber μ σ u_z Δz = 2 ∧
      (∀ i : Fin m,
        Δz * ((∑ k : Fin (m + 1),
            ∫ _z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
              (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHatDeriv1D k i Δz) +
          μ * σ * u_z * (∑ k : Fin (m + 1),
            ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
              (∑ j : Fin m, A_int j * cellHatDeriv1D k j Δz) * cellHat1D k i z₀ Δz z)) =
          μ * σ * u_z * Δz * (∑ k : Fin (m + 1),
            ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
              elementalAvg1D B_ext k.1 * cellHat1D k i z₀ Δz z)) ∧
      (2 * pecletNumber μ σ u_z Δz * Δz * (1 / Δz) * (∑ k : Fin (m + 1),
          ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
            p1CellInterp1D B_ext k.1 z₀ Δz z * cellHat1D k ⟨0, by norm_num⟩ z₀ Δz z) = 4 / 3) ∧
      (μ * σ * u_z * Δz * (∑ k : Fin (m + 1),
          ∫ z in gridNode1D z₀ Δz k.1..gridNode1D z₀ Δz (k.1 + 1),
            elementalAvg1D B_ext k.1 * cellHat1D k ⟨0, by norm_num⟩ z₀ Δz z) = 3 / 2) := by
  intro m z₀ Δz μ σ u_z A_int B_ext
  have hΔz : Δz ≠ 0 := by norm_num
  have hPe : pecletNumber μ σ u_z Δz = 2 := by rw [pecletNumber_def]; norm_num [μ, σ, u_z, Δz]
  have h0 : extNodal A_int 0 = 0 := extNodal_zero A_int
  have h1 : extNodal A_int 1 = -3 / 14 := by
    simpa [A_int] using extNodal_succ_node A_int ⟨0, by norm_num⟩
  have h2 : extNodal A_int 2 = 27 / 14 := by
    simpa [A_int] using extNodal_succ_node A_int ⟨1, by norm_num⟩
  have h3 : extNodal A_int 3 = 0 := extNodal_add_one_self A_int
  refine ⟨hPe, ?_, ?_, ?_⟩
  · intro i
    rw [weakForm1DLhs_interior m z₀ hΔz μ σ u_z A_int i,
      proposedWeakForm1DRhs m z₀ hΔz μ σ u_z B_ext i, hPe]
    fin_cases i
    · change (-1 - 2) * extNodal A_int 0 + 2 * extNodal A_int 1 + (-1 + 2) * extNodal A_int 2 =
          2 * 2 * Δz * ((B_ext 0 + 2 * B_ext 1 + B_ext 2) / 4)
      rw [h0, h1, h2]; norm_num [B_ext, Δz]
    · change (-1 - 2) * extNodal A_int 1 + 2 * extNodal A_int 2 + (-1 + 2) * extNodal A_int 3 =
          2 * 2 * Δz * ((B_ext 1 + 2 * B_ext 2 + B_ext 3) / 4)
      rw [h1, h2, h3]; norm_num [B_ext, Δz]
  · rw [galerkinWeakForm1DRhs m z₀ hΔz μ σ u_z B_ext ⟨0, by norm_num⟩, hPe]; norm_num [B_ext, Δz]
  · rw [proposedWeakForm1DRhs m z₀ hΔz μ σ u_z B_ext ⟨0, by norm_num⟩, hPe]; norm_num [B_ext, Δz]

/-- Three-point finitely supported sequence on `ℤ`, nonzero only at `-1, 0, 1`. -/
def threePointSeq (a_m1 a_0 a_1 : ℂ) (n : ℤ) : ℂ :=
  if n = -1 then a_m1 else if n = 0 then a_0 else if n = 1 then a_1 else 0

theorem threePointSeq_def (a_m1 a_0 a_1 : ℂ) :
    threePointSeq a_m1 a_0 a_1 =
      fun n ↦ if n = -1 then a_m1 else if n = 0 then a_0 else if n = 1 then a_1 else 0 := rfl

@[simp, grind =]
theorem threePointSeq_apply (a_m1 a_0 a_1 : ℂ) (n : ℤ) :
    threePointSeq a_m1 a_0 a_1 n =
      if n = -1 then a_m1 else if n = 0 then a_0 else if n = 1 then a_1 else 0 := rfl

private lemma zTransform1D_threePointSeq (a_m1 a_0 a_1 z : ℂ) :
    zTransform1DSummable (threePointSeq a_m1 a_0 a_1) z ∧
      zTransform1D (threePointSeq a_m1 a_0 a_1) z = a_m1 * z + a_0 + a_1 * z⁻¹ := by
  have hsupp : Function.support (threePointSeq a_m1 a_0 a_1) ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro n hn
    by_contra hnot
    have h' : n ≠ -1 ∧ n ≠ 0 ∧ n ≠ 1 := by
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
    exact hn (by simp [h'.1, h'.2.1, h'.2.2])
  refine ⟨zTransform1DSummable_of_finite_support
    ((Finset.finite_toSet {-1, 0, 1}).subset hsupp) z, ?_⟩
  rw [zTransform1D_eq_sum_of_support_subset hsupp z]
  have h01 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by norm_num
  have hm1 : (-1 : ℤ) ∉ insert (0 : ℤ) ({1} : Finset ℤ) := by norm_num
  rw [Finset.sum_insert hm1, Finset.sum_insert h01, Finset.sum_singleton]
  simp [add_assoc]

private lemma threePointSeq_stencil_eq {c₁ c₂ : ℤ →₀ ℂ}
    {a_m1 a_0 a_1 b_m1 b_0 b_1 : ℂ}
    (hc₁ : c₁.support ⊆ {-1, 0, 1}) (hc₂ : c₂.support ⊆ {-1, 0, 1})
    (hm2 : stencilApply1D c₁ (threePointSeq a_m1 a_0 a_1) (-2) =
      stencilApply1D c₂ (threePointSeq b_m1 b_0 b_1) (-2))
    (hm1 : stencilApply1D c₁ (threePointSeq a_m1 a_0 a_1) (-1) =
      stencilApply1D c₂ (threePointSeq b_m1 b_0 b_1) (-1))
    (h0 : stencilApply1D c₁ (threePointSeq a_m1 a_0 a_1) 0 =
      stencilApply1D c₂ (threePointSeq b_m1 b_0 b_1) 0)
    (h1 : stencilApply1D c₁ (threePointSeq a_m1 a_0 a_1) 1 =
      stencilApply1D c₂ (threePointSeq b_m1 b_0 b_1) 1)
    (h2 : stencilApply1D c₁ (threePointSeq a_m1 a_0 a_1) 2 =
      stencilApply1D c₂ (threePointSeq b_m1 b_0 b_1) 2) :
    stencilApply1D c₁ (threePointSeq a_m1 a_0 a_1) =
      stencilApply1D c₂ (threePointSeq b_m1 b_0 b_1) := by
  have hfar : ∀ c : ℤ →₀ ℂ, ∀ x₀ x₁ x₂ : ℂ, c.support ⊆ {-1, 0, 1} →
      ∀ n : ℤ, n ≤ -3 ∨ 3 ≤ n → stencilApply1D c (threePointSeq x₀ x₁ x₂) n = 0 :=
    fun c x₀ x₁ x₂ hc n hn ↦ Finset.sum_eq_zero fun k hk ↦ by
      have hkm := hc hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
      simp [show n + k ≠ -1 by omega, show n + k ≠ 0 by omega,
        show n + k ≠ 1 by omega]
  ext n
  rcases (show (n ≤ -3 ∨ 3 ≤ n) ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 by omega) with
    h | rfl | rfl | rfl | rfl | rfl
  · rw [hfar c₁ _ _ _ hc₁ n h, hfar c₂ _ _ _ hc₂ n h]
  · exact hm2
  · exact hm1
  · exact h0
  · exact h1
  · exact h2

/-- **Concrete nontrivial Z-transform transfer witness (`Pe = 2, Δz = 1 / 4, z = 2 * I`)**:
verifies both the proposed and Galerkin 1D transfer theorems on explicit complex sequences solving
the difference equations at `z = 2 * I`. -/
theorem zTransform1D_transfer_concrete_witness :
    let Pe : ℝ := 2
    let Δz : ℝ := 1 / 4
    let z : ℂ := 2 * Complex.I
    let A_p : ℤ → ℂ := threePointSeq 1 2 1
    let B_p : ℤ → ℂ := threePointSeq 4 8 (-12)
    let A_g : ℤ → ℂ := threePointSeq 1 4 1
    let B_g : ℤ → ℂ := threePointSeq 6 12 (-18)
    stencilApply1D (convDiffLhsStencil Pe) A_p = stencilApply1D (proposedRhsStencil1D Pe Δz) B_p ∧
      stencilApply1D (convDiffLhsStencil Pe) A_g = stencilApply1D (galerkinRhsStencil1D Pe Δz) B_g ∧
      zTransform1D B_p z ≠ 0 ∧ zTransform1D B_g z ≠ 0 ∧
      zTransform1D A_p z / zTransform1D B_p z =
        ((2 * (Pe : ℂ) * (Δz : ℂ)) / (4 * (-1 + (Pe : ℂ)))) *
          ((z + 1) ^ 2 / ((z - 1) * (z - (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ))))) ∧
      zTransform1D A_g z / zTransform1D B_g z =
        ((2 * (Pe : ℂ) * (Δz : ℂ)) / (6 * (-1 + (Pe : ℂ)))) *
          ((z ^ 2 + 4 * z + 1) /
            (z ^ 2 + (2 / (-1 + (Pe : ℂ))) * z + (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)))) := by
  intro Pe Δz z A_p B_p A_g B_g
  have hz0 : z ≠ 0 := by simp [z, Complex.I_ne_zero]
  have hz1 : z ≠ 1 := by intro h; have hre := congrArg Complex.re h; simp [z] at hre
  have hzp : z ≠ (-1 - (Pe : ℂ)) / (-1 + (Pe : ℂ)) := by
    intro h; have hre := congrArg Complex.re h; simp [z, Pe] at hre; norm_num at hre
  have hPe : Pe ≠ 1 := by norm_num [Pe]
  have hsupp3 : ∀ x₀ x₁ x₂ : ℂ,
      (Finsupp.single (-1 : ℤ) x₀ + Finsupp.single (0 : ℤ) x₁ +
        Finsupp.single (1 : ℤ) x₂).support ⊆ {-1, 0, 1} := fun x₀ x₁ x₂ k hk ↦ by
    by_contra hnot
    have hk' : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnot
    simp [Finsupp.mem_support_iff, hk'.1, hk'.2.1, hk'.2.2] at hk
  have hp_eq : stencilApply1D (convDiffLhsStencil Pe) A_p =
      stencilApply1D (proposedRhsStencil1D Pe Δz) B_p := by
    refine threePointSeq_stencil_eq (hsupp3 _ _ _) (hsupp3 _ _ _) ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [stencilApply1D_convDiffLhsStencil, stencilApply1D_proposedRhsStencil1D,
          threePointSeq_apply]
        norm_num [Pe, Δz]
  have hg_eq : stencilApply1D (convDiffLhsStencil Pe) A_g =
      stencilApply1D (galerkinRhsStencil1D Pe Δz) B_g := by
    refine threePointSeq_stencil_eq (hsupp3 _ _ _) (hsupp3 _ _ _) ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [stencilApply1D_convDiffLhsStencil, stencilApply1D_galerkinRhsStencil1D,
          threePointSeq_apply]
        norm_num [Pe, Δz]
  have hBp_ne : zTransform1D B_p z ≠ 0 := by
    dsimp only [B_p]
    rw [(zTransform1D_threePointSeq 4 8 (-12) z).2]
    intro h0; have hre := congrArg Complex.re h0; simp [z] at hre
  have hBg_ne : zTransform1D B_g z ≠ 0 := by
    dsimp only [B_g]
    rw [(zTransform1D_threePointSeq 6 12 (-18) z).2]
    intro h0; have hre := congrArg Complex.re h0; simp [z] at hre
  refine ⟨hp_eq, hg_eq, hBp_ne, hBg_ne, ?_, ?_⟩
  · exact proposed_zTransform1D_transfer hPe Δz hp_eq hz0 hz1 hzp
      (zTransform1D_threePointSeq 1 2 1 z).1 (zTransform1D_threePointSeq 4 8 (-12) z).1 hBp_ne
  · exact galerkin_zTransform1D_transfer hPe Δz hg_eq hz0 hz1 hzp
      (zTransform1D_threePointSeq 1 4 1 z).1 (zTransform1D_threePointSeq 6 12 (-18) z).1 hBg_ne

end ConcreteWitnesses

end Papers.arxiv_1608_01185
