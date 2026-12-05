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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1608_01185.Scheme2D

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Two-Dimensional Coupled Transfer-Function Elimination, GFEM Asymptotics, and Stability

Formalization of the second half of Section 2.2 of Subramanian–Kumar (`arXiv:1608.01185v2`,
lines 222–289):

1. **Coupled 2D Z-domain `3 × 3` linear system and exact intermediate elimination**:
   matrix `Papers.arxiv_1608_01185.eddySysMatrix2D`, RHS vectors
   `Papers.arxiv_1608_01185.gfemRhsVec2D` and
   `Papers.arxiv_1608_01185.proposedRhsVec2D`, bridge lemmas from 2D stencil Z-transforms, and
   exact elimination steps Eqs. (33), (34), and (35).
2. **GFEM `Pe → ∞` transfer limit (Eq. (27))**:
   `Papers.arxiv_1608_01185.gfemF1`, `Papers.arxiv_1608_01185.gfemF2`, exact 3×3 determinant and
   Cramer transfer ratio `Papers.arxiv_1608_01185.gfemTransfer2D`, polynomial factorizations with
   exact `-2 ± √3` roots (`Scheme1D.galerkinNumPoly1D_factor`), and rigorous `Pe → ∞` limit
   `Papers.arxiv_1608_01185.tendsto_gfemTransfer2D_atTop`.
3. **Proposed scheme Cramer transfer, `f_3(Z_m) ≡ 0` discrepancy, `zₙ = -1` nonvanishing,
   and `Z_m = 1` reduction (Eqs. (36)–(38))**:
   `Papers.arxiv_1608_01185.proposedF3`, polynomial factorization identities Eqs. (37) and (38),
   proof that `Papers.arxiv_1608_01185.literal2dptf1` vanishes identically, exact finite-`Pe`
   Cramer ratio `Papers.arxiv_1608_01185.proposedTransfer2D` retaining `(Z_n + 1)²` in its
   numerator, nonvanishing of `Papers.arxiv_1608_01185.eddySysDet2D` at `zₙ = -1` on `‖zₘ‖ = 1`,
   and exact reduction at `zₘ = 1` to the 1D proposed transfer equation.
4. **Finite-support 2D coupled-system solution and Eq. (36) counterexample witness**:
   explicit finitely supported `(ϕ, A_y, A_z, B_x)` built via `AddMonoidAlgebra ℂ (ℤ × ℤ)` and
   `Matrix.mulVec_cramer` solving all three 2D difference equations at `Pe = 2, u_z = 2, Δz = 1/4`,
   where `zTransform2D A_y 2 2 / zTransform2D B_x 2 2 = 243 / 880 ≠ 0` while `literal2dptf1 = 0`.

## Main declarations

* `Papers.arxiv_1608_01185.eddySysMatrix2D`, `Papers.arxiv_1608_01185.gfemRhsVec2D`,
  `Papers.arxiv_1608_01185.proposedRhsVec2D`,
  `Papers.arxiv_1608_01185.eddySysMatrix2D_mulVec_galerkin_eq`,
  `Papers.arxiv_1608_01185.eddySysMatrix2D_mulVec_proposed_eq`,
  `Papers.arxiv_1608_01185.elim2D_phi`,
  `Papers.arxiv_1608_01185.elim2D_phired_proposed`,
  `Papers.arxiv_1608_01185.elim2D_az_asymptotic_decomp`.
* `Papers.arxiv_1608_01185.gfemF1`, `Papers.arxiv_1608_01185.gfemF2`,
  `Papers.arxiv_1608_01185.gfemF1_eq_gfemF2`,
  `Papers.arxiv_1608_01185.eddySysDet2D`, `Papers.arxiv_1608_01185.det_eddySysMatrix2D`,
  `Papers.arxiv_1608_01185.gfemAyNum2D`, `Papers.arxiv_1608_01185.gfemTransfer2D`,
  `Papers.arxiv_1608_01185.cramer_ay_gfem`,
  `Papers.arxiv_1608_01185.tendsto_gfemTransfer2D_atTop`.
* `Papers.arxiv_1608_01185.proposedF3`, `Papers.arxiv_1608_01185.proposedF3_eq_zero`,
  `Papers.arxiv_1608_01185.proposed_2dptfnm_eq`, `Papers.arxiv_1608_01185.proposed_2dptfdn_eq`,
  `Papers.arxiv_1608_01185.literal2dptf1`, `Papers.arxiv_1608_01185.literal2dptf1_eq_zero`,
  `Papers.arxiv_1608_01185.proposedAyNum2D`,
  `Papers.arxiv_1608_01185.proposedAyNum2D_eq_factor`,
  `Papers.arxiv_1608_01185.proposedTransfer2D`, `Papers.arxiv_1608_01185.cramer_ay_proposed`,
  `Papers.arxiv_1608_01185.eddySysDet2D_neg_one_ne_zero`,
  `Papers.arxiv_1608_01185.proposed_zm_one_eq_1D`,
  `Papers.arxiv_1608_01185.not_literal2dptf1_eq_proposedTransfer_witness`.

## Source correspondence

Corresponds to `iet_SS_UK.tex` (`arXiv:1608.01185v2`), Section 2.2 (lines 222–289):
Eq. (27) (lines 226–229), Eq. (33) (line 257), Eq. (34) (line 262), Eq. (35) (line 267),
Eq. (36) (line 271), Eq. (37) (lines 275–277), and Eq. (38) (line 279).

## Formalization notes

* Lines 270–288 (Eqs. (36)–(38) and unnumbered lines 283–287, `arXiv:1608.01185v2`): dropping the
  lower-order terms in `1 / Pe` before combining Eqs. (33), (35), and (30) yields numerator factor
  `f_3(Z_m) = (Z_m^2 - 2Z_m + 1)(Z_m^2 + 2Z_m + 1) - (Z_m^2 - 1)^2 = 0`
  identically (`Papers.arxiv_1608_01185.proposedF3_eq_zero`), so
  `Papers.arxiv_1608_01185.literal2dptf1` evaluates to `0` everywhere
  (`Papers.arxiv_1608_01185.literal2dptf1_eq_zero`). Retaining the full coupled 3×3 elimination
  yields `Papers.arxiv_1608_01185.proposedTransfer2D`, whose exact nonzero `O(Pe)` Cramer
  numerator `Papers.arxiv_1608_01185.proposedAyNum2D` (subleading relative to the identically
  vanishing `O(Pe^2)` term, giving an `O(1 / Pe)` transfer ratio against the `O(Pe^2)` determinant
  `Papers.arxiv_1608_01185.eddySysDet2D`) preserves `(Z_n + 1)^2` and whose denominator is
  nonvanishing at `Z_n = -1` on `‖Z_m‖ = 1`
  (`Papers.arxiv_1608_01185.not_literal2dptf1_eq_proposedTransfer_witness`).
-/

@[expose] public section

namespace Papers.arxiv_1608_01185

open Complex Filter Matrix Topology

/-! ### 1. Coupled 2D Z-Domain System and Exact Elimination -/

section CoupledSystem2D

/-- Coupled 2D Z-domain `3 × 3` system matrix for `(Φ, A_y, A_z)` encoding the Z-transformed
`A_z`, `ϕ`, and `A_y` discrete finite-element stencil equations. -/
noncomputable def eddySysMatrix2D (Pe u_z : ℝ) (zₙ zₘ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ2 zₙ zₘ
    | 0, 1 => 0
    | 0, 2 => -(1 / 3 : ℂ) * symS1 zₙ zₘ
    | 1, 0 => (1 / 3 : ℂ) * symS1 zₙ zₘ
    | 1, 1 => ((u_z / 4 : ℝ) : ℂ) * symS2 zₙ zₘ
    | 1, 2 => -((u_z / 6 : ℝ) : ℂ) * symS3 zₙ zₘ
    | 2, 0 => ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ1 zₙ zₘ
    | 2, 1 => -(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ
    | 2, 2 => -((Pe / 6 : ℝ) : ℂ) * symQ1 zₙ zₘ

theorem eddySysMatrix2D_def (Pe u_z : ℝ) (zₙ zₘ : ℂ) :
    eddySysMatrix2D Pe u_z zₙ zₘ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ2 zₙ zₘ
      | 0, 1 => 0
      | 0, 2 => -(1 / 3 : ℂ) * symS1 zₙ zₘ
      | 1, 0 => (1 / 3 : ℂ) * symS1 zₙ zₘ
      | 1, 1 => ((u_z / 4 : ℝ) : ℂ) * symS2 zₙ zₘ
      | 1, 2 => -((u_z / 6 : ℝ) : ℂ) * symS3 zₙ zₘ
      | 2, 0 => ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ1 zₙ zₘ
      | 2, 1 => -(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ
      | 2, 2 => -((Pe / 6 : ℝ) : ℂ) * symQ1 zₙ zₘ := rfl

/-- Standard Galerkin RHS coefficient vector in `(Φ, A_y, A_z)` ordering. -/
noncomputable def gfemRhsVec2D (Pe u_z Δz : ℝ) (zₙ zₘ : ℂ) : Fin 3 → ℂ :=
  ![0, ((u_z * Δz / 12 : ℝ) : ℂ) * symQ1 zₙ zₘ, ((Pe * Δz / 18 : ℝ) : ℂ) * symM1 zₙ zₘ]

theorem gfemRhsVec2D_def (Pe u_z Δz : ℝ) (zₙ zₘ : ℂ) :
    gfemRhsVec2D Pe u_z Δz zₙ zₘ =
      ![0, ((u_z * Δz / 12 : ℝ) : ℂ) * symQ1 zₙ zₘ, ((Pe * Δz / 18 : ℝ) : ℂ) * symM1 zₙ zₘ] :=
  rfl

/-- Proposed elemental-average RHS coefficient vector in `(Φ, A_y, A_z)` ordering. -/
noncomputable def proposedRhsVec2D (Pe u_z Δz : ℝ) (zₙ zₘ : ℂ) : Fin 3 → ℂ :=
  ![0, ((u_z * Δz / 8 : ℝ) : ℂ) * symR1 zₙ zₘ, ((Pe * Δz / 8 : ℝ) : ℂ) * symN1 zₙ zₘ]

theorem proposedRhsVec2D_def (Pe u_z Δz : ℝ) (zₙ zₘ : ℂ) :
    proposedRhsVec2D Pe u_z Δz zₙ zₘ =
      ![0, ((u_z * Δz / 8 : ℝ) : ℂ) * symR1 zₙ zₘ, ((Pe * Δz / 8 : ℝ) : ℂ) * symN1 zₙ zₘ] :=
  rfl

private lemma mulVec_eddySysMatrix2D_apply (Pe u_z : ℝ) (zₙ zₘ Φ A_y A_z : ℂ) :
    eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z] =
      ![((Pe / (6 * u_z) : ℝ) : ℂ) * symQ2 zₙ zₘ * Φ - (1 / 3 : ℂ) * symS1 zₙ zₘ * A_z,
        (1 / 3 : ℂ) * symS1 zₙ zₘ * Φ + ((u_z / 4 : ℝ) : ℂ) * symS2 zₙ zₘ * A_y -
          ((u_z / 6 : ℝ) : ℂ) * symS3 zₙ zₘ * A_z,
        ((Pe / (6 * u_z) : ℝ) : ℂ) * symQ1 zₙ zₘ * Φ +
          (-(1 / 3 : ℂ) * symS1 zₙ zₘ + ((Pe / 6 : ℝ) : ℂ) * symQ2 zₙ zₘ) * A_y -
          ((Pe / 6 : ℝ) : ℂ) * symQ1 zₙ zₘ * A_z] := by
  ext i
  fin_cases i <;>
    simp [eddySysMatrix2D_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Coupled Z-domain Galerkin system**: any Z-transform summable solution of the 2D GFEM
stencil equations satisfies `eddySysMatrix2D *ᵥ ![Φ, A_y, A_z] = B_x • gfemRhsVec2D`. -/
theorem eddySysMatrix2D_mulVec_galerkin_eq (Pe u_z Δz : ℝ) {ϕ A_y A_z B_x : ℤ → ℤ → ℂ}
    {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (h1 : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q2Stencil2D ϕ n m -
        (1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_z n m = 0)
    (h2 : ∀ n m : ℤ,
      (1 / 3 : ℂ) * stencilApply2D s1Stencil2D ϕ n m +
        ((u_z / 4 : ℝ) : ℂ) * stencilApply2D s2Stencil2D A_y n m -
        ((u_z / 6 : ℝ) : ℂ) * stencilApply2D s3Stencil2D A_z n m =
      ((u_z * Δz / 12 : ℝ) : ℂ) * stencilApply2D q1Stencil2D B_x n m)
    (h3 : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D ϕ n m +
        (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m) -
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D A_z n m =
      ((Pe * Δz / 18 : ℝ) : ℂ) * stencilApply2D m1Stencil2D B_x n m) :
    eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ
        ![zTransform2D ϕ zₙ zₘ, zTransform2D A_y zₙ zₘ, zTransform2D A_z zₙ zₘ] =
      zTransform2D B_x zₙ zₘ • gfemRhsVec2D Pe u_z Δz zₙ zₘ := by
  have e1 := zTransform2D_2dazzc1 Pe u_z hzₙ hzₘ hϕ hAz h1
  have e2 := zTransform2D_2dphizc1g u_z Δz hzₙ hzₘ hϕ hAy hAz hBx h2
  have e3 := zTransform2D_2dayzc1g Pe u_z Δz hzₙ hzₘ hϕ hAy hAz hBx h3
  rw [mulVec_eddySysMatrix2D_apply, gfemRhsVec2D_def]
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]; push_cast at e1 ⊢; linear_combination e1
  · simp only [Pi.smul_apply, smul_eq_mul]; push_cast at e2 ⊢; linear_combination e2
  · simp only [Pi.smul_apply, smul_eq_mul]; push_cast at e3 ⊢; linear_combination e3

/-- **Coupled Z-domain proposed system**: any Z-transform summable solution of the 2D proposed
stencil equations satisfies `eddySysMatrix2D *ᵥ ![Φ, A_y, A_z] = B_x • proposedRhsVec2D`. -/
theorem eddySysMatrix2D_mulVec_proposed_eq (Pe u_z Δz : ℝ) {ϕ A_y A_z B_x : ℤ → ℤ → ℂ}
    {zₙ zₘ : ℂ} (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0)
    (hϕ : zTransform2DSummable ϕ zₙ zₘ) (hAy : zTransform2DSummable A_y zₙ zₘ)
    (hAz : zTransform2DSummable A_z zₙ zₘ) (hBx : zTransform2DSummable B_x zₙ zₘ)
    (h1 : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q2Stencil2D ϕ n m -
        (1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_z n m = 0)
    (h2 : ∀ n m : ℤ,
      (1 / 3 : ℂ) * stencilApply2D s1Stencil2D ϕ n m +
        ((u_z / 4 : ℝ) : ℂ) * stencilApply2D s2Stencil2D A_y n m -
        ((u_z / 6 : ℝ) : ℂ) * stencilApply2D s3Stencil2D A_z n m =
      ((u_z * Δz / 8 : ℝ) : ℂ) * stencilApply2D r1Stencil2D B_x n m)
    (h3 : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D ϕ n m +
        (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m) -
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D A_z n m =
      ((Pe * Δz / 8 : ℝ) : ℂ) * stencilApply2D n1Stencil2D B_x n m) :
    eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ
        ![zTransform2D ϕ zₙ zₘ, zTransform2D A_y zₙ zₘ, zTransform2D A_z zₙ zₘ] =
      zTransform2D B_x zₙ zₘ • proposedRhsVec2D Pe u_z Δz zₙ zₘ := by
  have e1 := zTransform2D_2dazzc1 Pe u_z hzₙ hzₘ hϕ hAz h1
  have e2 := zTransform2D_2dphizc1 u_z Δz hzₙ hzₘ hϕ hAy hAz hBx h2
  have e3 := zTransform2D_2dayzc1 Pe u_z Δz hzₙ hzₘ hϕ hAy hAz hBx h3
  rw [mulVec_eddySysMatrix2D_apply, proposedRhsVec2D_def]
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]; push_cast at e1 ⊢; linear_combination e1
  · simp only [Pi.smul_apply, smul_eq_mul]; push_cast at e2 ⊢; linear_combination e2
  · simp only [Pi.smul_apply, smul_eq_mul]; push_cast at e3 ⊢; linear_combination e3

/-- **Elimination of `ϕ` from the Z-domain `A_z` equation**:
from row `0` of `eddySysMatrix2D`, when `Pe ≠ 0`, `u_z ≠ 0`, and `[Q2](zₙ, zₘ) ≠ 0`,
`Φ = (2 u_z / Pe) * ([S1] / [Q2]) * A_z`. -/
theorem elim2D_phi {Pe u_z : ℝ} (hPe : Pe ≠ 0) (hu : u_z ≠ 0) {zₙ zₘ : ℂ}
    (hQ2 : symQ2 zₙ zₘ ≠ 0) {Φ A_y A_z : ℂ}
    (h0 : (eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z]) 0 = 0) :
    Φ = (2 * (u_z : ℂ) / (Pe : ℂ)) * (symS1 zₙ zₘ / symQ2 zₙ zₘ) * A_z := by
  rw [mulVec_eddySysMatrix2D_apply] at h0
  simp only [Matrix.cons_val_zero] at h0
  have hPeC : (Pe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPe
  have huC : (u_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hmul : ((Pe : ℂ) / (6 * (u_z : ℂ))) * symQ2 zₙ zₘ * Φ =
      (1 / 3 : ℂ) * symS1 zₙ zₘ * A_z := by
    push_cast at h0
    linear_combination h0
  have hcoeff : ((Pe : ℂ) / (6 * (u_z : ℂ))) * symQ2 zₙ zₘ ≠ 0 :=
    mul_ne_zero (div_ne_zero hPeC (mul_ne_zero (by norm_num) huC)) hQ2
  apply mul_left_cancel₀ hcoeff
  rw [hmul]
  field_simp [hPeC, huC, hQ2]
  ring

/-- **Eliminated `ϕ`-reduced `A_y–A_z` equation**:
substituting `Φ` from `elim2D_phi` into row `1` of the proposed 2D Z-domain system. -/
theorem elim2D_phired_proposed {Pe u_z : ℝ} (hPe : Pe ≠ 0) (hu : u_z ≠ 0) (Δz : ℝ)
    {zₙ zₘ : ℂ} (hQ2 : symQ2 zₙ zₘ ≠ 0) {Φ A_y A_z B_x : ℂ}
    (hrow : eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z] =
      B_x • proposedRhsVec2D Pe u_z Δz zₙ zₘ) :
    ((4 * (u_z : ℂ) * symS1 zₙ zₘ ^ 2 - (u_z : ℂ) * (Pe : ℂ) * symS3 zₙ zₘ * symQ2 zₙ zₘ) /
        (6 * (Pe : ℂ) * symQ2 zₙ zₘ)) * A_z +
      ((u_z : ℂ) / 4) * symS2 zₙ zₘ * A_y =
      ((u_z : ℂ) * (Δz : ℂ) / 8) * symR1 zₙ zₘ * B_x := by
  have h0 : (eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z]) 0 = 0 := by
    rw [hrow, proposedRhsVec2D_def]; simp
  have h1 : (eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z]) 1 =
      B_x * (((u_z * Δz / 8 : ℝ) : ℂ) * symR1 zₙ zₘ) := by
    rw [hrow, proposedRhsVec2D_def]; simp
  have hPhi := elim2D_phi hPe hu hQ2 h0
  rw [mulVec_eddySysMatrix2D_apply] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  rw [hPhi] at h1
  have hPeC : (Pe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPe
  push_cast at h1 ⊢
  calc ((4 * (u_z : ℂ) * symS1 zₙ zₘ ^ 2 - (u_z : ℂ) * (Pe : ℂ) * symS3 zₙ zₘ * symQ2 zₙ zₘ) /
          (6 * (Pe : ℂ) * symQ2 zₙ zₘ)) * A_z + ((u_z : ℂ) / 4) * symS2 zₙ zₘ * A_y
      = (1 / 3 : ℂ) * symS1 zₙ zₘ *
          (2 * (u_z : ℂ) / (Pe : ℂ) * (symS1 zₙ zₘ / symQ2 zₙ zₘ) * A_z) +
          (u_z : ℂ) / 4 * symS2 zₙ zₘ * A_y - (u_z : ℂ) / 6 * symS3 zₙ zₘ * A_z := by
        field_simp [hPeC, hQ2]; ring
    _ = ((u_z : ℂ) * (Δz : ℂ) / 8) * symR1 zₙ zₘ * B_x := by
        linear_combination h1

/-- **Exact `A_z` decomposition separating the leading terms from the `O(1/Pe)` remainder**. -/
theorem elim2D_az_asymptotic_decomp {Pe u_z : ℝ} (hPe : Pe ≠ 0) (hu : u_z ≠ 0) (Δz : ℝ)
    {zₙ zₘ : ℂ} (hQ2 : symQ2 zₙ zₘ ≠ 0) (hS3 : symS3 zₙ zₘ ≠ 0) {Φ A_y A_z B_x : ℂ}
    (hrow : eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z] =
      B_x • proposedRhsVec2D Pe u_z Δz zₙ zₘ) :
    A_z = (3 * symS2 zₙ zₘ / (2 * symS3 zₙ zₘ)) * A_y -
        (3 * (Δz : ℂ) * symR1 zₙ zₘ / (4 * symS3 zₙ zₘ)) * B_x +
      (4 * symS1 zₙ zₘ ^ 2 / ((Pe : ℂ) * symS3 zₙ zₘ * symQ2 zₙ zₘ)) * A_z := by
  have hred := elim2D_phired_proposed hPe hu Δz hQ2 hrow
  have hPeC : (Pe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPe
  have huC : (u_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hmul : (u_z : ℂ) * symS3 zₙ zₘ / 6 * A_z =
      (u_z : ℂ) * symS3 zₙ zₘ / 6 *
        ((3 * symS2 zₙ zₘ / (2 * symS3 zₙ zₘ)) * A_y -
          (3 * (Δz : ℂ) * symR1 zₙ zₘ / (4 * symS3 zₙ zₘ)) * B_x +
          (4 * symS1 zₙ zₘ ^ 2 / ((Pe : ℂ) * symS3 zₙ zₘ * symQ2 zₙ zₘ)) * A_z) := by
    have hL : (u_z : ℂ) * symS3 zₙ zₘ / 6 * A_z =
        ((u_z : ℂ) / 4) * symS2 zₙ zₘ * A_y - ((u_z : ℂ) * (Δz : ℂ) / 8) * symR1 zₙ zₘ * B_x +
          (4 * (u_z : ℂ) * symS1 zₙ zₘ ^ 2 / (6 * (Pe : ℂ) * symQ2 zₙ zₘ)) * A_z := by
      have h' : (4 * (u_z : ℂ) * symS1 zₙ zₘ ^ 2 -
              (u_z : ℂ) * (Pe : ℂ) * symS3 zₙ zₘ * symQ2 zₙ zₘ) /
            (6 * (Pe : ℂ) * symQ2 zₙ zₘ) * A_z =
          4 * (u_z : ℂ) * symS1 zₙ zₘ ^ 2 / (6 * (Pe : ℂ) * symQ2 zₙ zₘ) * A_z -
            (u_z : ℂ) * symS3 zₙ zₘ / 6 * A_z := by
        field_simp [hPeC, hQ2]
      linear_combination h' - hred
    rw [hL]
    field_simp [hPeC, huC, hQ2, hS3]; ring
  exact mul_left_cancel₀ (div_ne_zero (mul_ne_zero huC hS3) (by norm_num)) hmul

end CoupledSystem2D

/-! ### 2. GFEM Transfer Function, `Pe → ∞` Limit, and `-2 ± √3` Zeros -/

section GFEMTransfer2D

/-- Transverse GFEM numerator factor
`f_1(Z_m) = 2(Z_m^2 - 2Z_m + 1)(Z_m^2 + 4Z_m + 1) - 3(Z_m^2 - 1)^2`. -/
def gfemF1 (zₘ : ℂ) : ℂ :=
  2 * (zₘ ^ 2 - 2 * zₘ + 1) * (zₘ ^ 2 + 4 * zₘ + 1) - 3 * (zₘ ^ 2 - 1) ^ 2

theorem gfemF1_def (zₘ : ℂ) :
    gfemF1 zₘ = 2 * (zₘ ^ 2 - 2 * zₘ + 1) * (zₘ ^ 2 + 4 * zₘ + 1) - 3 * (zₘ ^ 2 - 1) ^ 2 := rfl

/-- Transverse denominator factor `f_2(Z_m) = -(Z_m - 1)^4` appearing in the 2D `Pe²`
denominator factorization. -/
def gfemF2 (zₘ : ℂ) : ℂ := -(zₘ - 1) ^ 4

theorem gfemF2_def (zₘ : ℂ) : gfemF2 zₘ = -(zₘ - 1) ^ 4 := rfl

/-- Algebraic coincidence `gfemF1 zₘ = gfemF2 zₘ = -(zₘ - 1)^4`. -/
theorem gfemF1_eq_gfemF2 (zₘ : ℂ) : gfemF1 zₘ = gfemF2 zₘ := by
  rw [gfemF1_def, gfemF2_def]; ring

/-- Closed-form determinant of `eddySysMatrix2D Pe u_z zₙ zₘ` (independent of `u_z ≠ 0`). -/
noncomputable def eddySysDet2D (Pe : ℝ) (zₙ zₘ : ℂ) : ℂ :=
  (Pe : ℂ) ^ 2 / 432 * symQ2 zₙ zₘ *
      (2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ) -
    (Pe : ℂ) / 108 * symQ2 zₙ zₘ * symS1 zₙ zₘ * symS3 zₙ zₘ + (symS1 zₙ zₘ) ^ 3 / 27 -
    (Pe : ℂ) / 54 * (symS1 zₙ zₘ) ^ 2 * symQ2 zₙ zₘ +
    (Pe : ℂ) / 72 * symS1 zₙ zₘ * symS2 zₙ zₘ * symQ1 zₙ zₘ

theorem eddySysDet2D_def (Pe : ℝ) (zₙ zₘ : ℂ) :
    eddySysDet2D Pe zₙ zₘ =
      (Pe : ℂ) ^ 2 / 432 * symQ2 zₙ zₘ *
          (2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ) -
        (Pe : ℂ) / 108 * symQ2 zₙ zₘ * symS1 zₙ zₘ * symS3 zₙ zₘ + (symS1 zₙ zₘ) ^ 3 / 27 -
        (Pe : ℂ) / 54 * (symS1 zₙ zₘ) ^ 2 * symQ2 zₙ zₘ +
        (Pe : ℂ) / 72 * symS1 zₙ zₘ * symS2 zₙ zₘ * symQ1 zₙ zₘ := rfl

/-- Exact `3 × 3` determinant identity `(eddySysMatrix2D Pe u_z zₙ zₘ).det = eddySysDet2D Pe zₙ zₘ`
for `u_z ≠ 0`. -/
theorem det_eddySysMatrix2D {Pe u_z : ℝ} (hu : u_z ≠ 0) (zₙ zₘ : ℂ) :
    (eddySysMatrix2D Pe u_z zₙ zₘ).det = eddySysDet2D Pe zₙ zₘ := by
  have huC : (u_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  rw [Matrix.det_fin_three, eddySysMatrix2D_def, eddySysDet2D_def]
  simp only [Matrix.of_apply]
  push_cast
  field_simp [huC]; ring

/-- Closed-form Cramer numerator `det ((eddySysMatrix2D).updateCol 1 (gfemRhsVec2D))` for GFEM. -/
noncomputable def gfemAyNum2D (Pe Δz : ℝ) (zₙ zₘ : ℂ) : ℂ :=
  (Pe : ℂ) ^ 2 * (Δz : ℂ) / 1296 * symQ2 zₙ zₘ *
      (2 * symS3 zₙ zₘ * symM1 zₙ zₘ - 3 * symQ1 zₙ zₘ ^ 2) -
    (Pe : ℂ) * (Δz : ℂ) / 162 * symS1 zₙ zₘ ^ 2 * symM1 zₙ zₘ +
    (Pe : ℂ) * (Δz : ℂ) / 216 * symS1 zₙ zₘ * symQ1 zₙ zₘ ^ 2

theorem gfemAyNum2D_def (Pe Δz : ℝ) (zₙ zₘ : ℂ) :
    gfemAyNum2D Pe Δz zₙ zₘ =
      (Pe : ℂ) ^ 2 * (Δz : ℂ) / 1296 * symQ2 zₙ zₘ *
          (2 * symS3 zₙ zₘ * symM1 zₙ zₘ - 3 * symQ1 zₙ zₘ ^ 2) -
        (Pe : ℂ) * (Δz : ℂ) / 162 * symS1 zₙ zₘ ^ 2 * symM1 zₙ zₘ +
        (Pe : ℂ) * (Δz : ℂ) / 216 * symS1 zₙ zₘ * symQ1 zₙ zₘ ^ 2 := rfl

private theorem det_updateCol_gfemRhsVec2D {Pe u_z : ℝ} (hu : u_z ≠ 0) (Δz : ℝ) (zₙ zₘ : ℂ) :
    ((eddySysMatrix2D Pe u_z zₙ zₘ).updateCol 1 (gfemRhsVec2D Pe u_z Δz zₙ zₘ)).det =
      gfemAyNum2D Pe Δz zₙ zₘ := by
  have huC : (u_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  rw [Matrix.det_fin_three, eddySysMatrix2D_def, gfemRhsVec2D_def, gfemAyNum2D_def]
  simp only [Matrix.updateCol_apply, Matrix.of_apply, Fin.isValue]
  push_cast
  field_simp [huC]; ring

/-- Exact finite-`Pe` GFEM 2D transfer function `A_y / B_x` via `3 × 3` Cramer elimination. -/
noncomputable def gfemTransfer2D (Pe Δz : ℝ) (zₙ zₘ : ℂ) : ℂ :=
  gfemAyNum2D Pe Δz zₙ zₘ / eddySysDet2D Pe zₙ zₘ

theorem gfemTransfer2D_def (Pe Δz : ℝ) (zₙ zₘ : ℂ) :
    gfemTransfer2D Pe Δz zₙ zₘ = gfemAyNum2D Pe Δz zₙ zₘ / eddySysDet2D Pe zₙ zₘ := rfl

/-- Exact Cramer transfer formula for GFEM: any solution of the coupled 2D Z-domain system with
`eddySysDet2D Pe zₙ zₘ ≠ 0` and `B_x ≠ 0` satisfies `A_y / B_x = gfemTransfer2D Pe Δz zₙ zₘ`. -/
theorem cramer_ay_gfem {Pe u_z : ℝ} (hu : u_z ≠ 0) (Δz : ℝ) {zₙ zₘ Φ A_y A_z B_x : ℂ}
    (hsys : eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z] =
      B_x • gfemRhsVec2D Pe u_z Δz zₙ zₘ)
    (hdet : eddySysDet2D Pe zₙ zₘ ≠ 0) (hBx : B_x ≠ 0) :
    A_y / B_x = gfemTransfer2D Pe Δz zₙ zₘ := by
  set M := eddySysMatrix2D Pe u_z zₙ zₘ
  have hcr := congrArg (fun v ↦ v 1) (Matrix.mulVec_cramer M (gfemRhsVec2D Pe u_z Δz zₙ zₘ))
  have hMdet : M.det = eddySysDet2D Pe zₙ zₘ := det_eddySysMatrix2D hu zₙ zₘ
  have hcr_num : M.cramer (gfemRhsVec2D Pe u_z Δz zₙ zₘ) 1 = gfemAyNum2D Pe Δz zₙ zₘ := by
    rw [Matrix.cramer_apply]; exact det_updateCol_gfemRhsVec2D hu Δz zₙ zₘ
  have huniq : M *ᵥ (B_x • M.cramer (gfemRhsVec2D Pe u_z Δz zₙ zₘ) - M.det • ![Φ, A_y, A_z]) =
      0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hsys, Matrix.mulVec_cramer]
    simp [smul_smul, mul_comm B_x M.det]
  have hzero : B_x • M.cramer (gfemRhsVec2D Pe u_z Δz zₙ zₘ) - M.det • ![Φ, A_y, A_z] = 0 := by
    have hinv : M⁻¹ *ᵥ (M *ᵥ
        (B_x • M.cramer (gfemRhsVec2D Pe u_z Δz zₙ zₘ) - M.det • ![Φ, A_y, A_z])) = 0 := by
      rw [huniq, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr (hMdet ▸ hdet)),
      Matrix.one_mulVec] at hinv
  have h1 := congrArg (fun v : Fin 3 → ℂ ↦ v 1) hzero
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  rw [hMdet, hcr_num] at h1
  rw [gfemTransfer2D_def, div_eq_div_iff hBx hdet]
  linear_combination -h1

/-- Polynomial factorization of the `Pe²` GFEM numerator polynomial:
`2 [S3][M1] - 3 [Q1]^2 = (Z_n^2 + 4Z_n + 1)^2 * f_1(Z_m)`. -/
theorem gfemNumPoly_factor (zₙ zₘ : ℂ) :
    2 * symS3 zₙ zₘ * symM1 zₙ zₘ - 3 * symQ1 zₙ zₘ ^ 2 =
      (zₙ ^ 2 + 4 * zₙ + 1) ^ 2 * gfemF1 zₘ := by
  rw [symS3_eq_factor, symM1_eq_factor, symQ1_eq_factor, gfemF1_def]; ring

/-- Polynomial factorization of the common `Pe²` denominator polynomial:
`2 [S3][Q2] - 3 [Q1][S2] = (Z_n^2 + 4Z_n + 1) * (Z_n^2 - 1) * gfemF2 Z_m`. -/
theorem commonDenPoly_factor (zₙ zₘ : ℂ) :
    2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ =
      (zₙ ^ 2 + 4 * zₙ + 1) * (zₙ ^ 2 - 1) * gfemF2 zₘ := by
  rw [symS3_eq_factor, symQ2_eq_factor, symQ1_eq_factor, symS2_eq_factor, gfemF2_def]; ring

private lemma tendsto_inv_real_complex_atTop :
    Tendsto (fun Pe : ℝ ↦ ((Pe : ℂ)⁻¹)) atTop (𝓝 0) := by
  have hr : Tendsto (fun Pe : ℝ ↦ Pe⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr

/-- **GFEM `Pe → ∞` transfer limit**:
for `zₙ ≠ 1, -1`, `zₙ^2 + 4zₙ + 1 ≠ 0`, `zₘ ≠ 1`, and `symQ2 zₙ zₘ ≠ 0`, the exact 3×3
Cramer GFEM transfer function converges as `Pe → ∞` to
`(Δz / 3) * (Z_n - (-2 + √3))(Z_n - (-2 - √3)) gfemF1 zₘ / ((Z_n - 1)(Z_n + 1) gfemF2 zₘ)`. -/
theorem tendsto_gfemTransfer2D_atTop (Δz : ℝ) {zₙ zₘ : ℂ}
    (hQ2 : symQ2 zₙ zₘ ≠ 0) (hn_poly : zₙ ^ 2 + 4 * zₙ + 1 ≠ 0)
    (hn1 : zₙ ≠ 1) (hnm1 : zₙ ≠ -1) (hm1 : zₘ ≠ 1) :
    Tendsto (fun Pe : ℝ ↦ gfemTransfer2D Pe Δz zₙ zₘ) atTop
      (𝓝 (((Δz : ℂ) / 3) *
        (((zₙ - ((-2 + Real.sqrt 3 : ℝ) : ℂ)) * (zₙ - ((-2 - Real.sqrt 3 : ℝ) : ℂ)) *
          gfemF1 zₘ) / ((zₙ - 1) * (zₙ + 1) * gfemF2 zₘ)))) := by
  let numL : ℂ :=
    (Δz : ℂ) / 1296 * symQ2 zₙ zₘ * (2 * symS3 zₙ zₘ * symM1 zₙ zₘ - 3 * symQ1 zₙ zₘ ^ 2)
  let bNum : ℂ :=
    -(Δz : ℂ) / 162 * symS1 zₙ zₘ ^ 2 * symM1 zₙ zₘ +
      (Δz : ℂ) / 216 * symS1 zₙ zₘ * symQ1 zₙ zₘ ^ 2
  let denL : ℂ :=
    (1 / 432 : ℂ) * symQ2 zₙ zₘ * (2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ)
  let bDen : ℂ :=
    -(1 / 108 : ℂ) * symQ2 zₙ zₘ * symS1 zₙ zₘ * symS3 zₙ zₘ -
      (1 / 54 : ℂ) * symS1 zₙ zₘ ^ 2 * symQ2 zₙ zₘ +
      (1 / 72 : ℂ) * symS1 zₙ zₘ * symS2 zₙ zₘ * symQ1 zₙ zₘ
  let cDen : ℂ := (symS1 zₙ zₘ) ^ 3 / 27
  have hf2 : gfemF2 zₘ ≠ 0 := by
    rw [gfemF2_def, neg_ne_zero]; exact pow_ne_zero 4 (sub_ne_zero.mpr hm1)
  have hden_poly : 2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ ≠ 0 := by
    rw [commonDenPoly_factor]
    have hn2 : zₙ ^ 2 - 1 ≠ 0 := by
      rw [show zₙ ^ 2 - 1 = (zₙ - 1) * (zₙ + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hn1) (add_eq_zero_iff_eq_neg.not.mpr hnm1)
    exact mul_ne_zero (mul_ne_zero hn_poly hn2) hf2
  have hdenL : denL ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hQ2) hden_poly
  have hinv := tendsto_inv_real_complex_atTop
  have hinv2 : Tendsto (fun Pe : ℝ ↦ ((Pe : ℂ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hinv.pow 2
  have hnumT : Tendsto (fun Pe : ℝ ↦ numL + bNum * (Pe : ℂ)⁻¹) atTop (𝓝 numL) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hdenT : Tendsto (fun Pe : ℝ ↦ denL + bDen * (Pe : ℂ)⁻¹ + cDen * ((Pe : ℂ)⁻¹) ^ 2)
      atTop (𝓝 denL) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul hinv2)
  have hdiv : Tendsto (fun Pe : ℝ ↦ (numL + bNum * (Pe : ℂ)⁻¹) /
      (denL + bDen * (Pe : ℂ)⁻¹ + cDen * ((Pe : ℂ)⁻¹) ^ 2)) atTop (𝓝 (numL / denL)) :=
    hnumT.div hdenT hdenL
  have hlim_eq : numL / denL = ((Δz : ℂ) / 3) *
      (((zₙ - ((-2 + Real.sqrt 3 : ℝ) : ℂ)) * (zₙ - ((-2 - Real.sqrt 3 : ℝ) : ℂ)) *
        gfemF1 zₘ) / ((zₙ - 1) * (zₙ + 1) * gfemF2 zₘ)) := by
    dsimp only [numL, denL]
    rw [gfemNumPoly_factor, commonDenPoly_factor, ← galerkinNumPoly1D_factor zₙ]
    have hn2 : (zₙ - 1) * (zₙ + 1) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hn1) (add_eq_zero_iff_eq_neg.not.mpr hnm1)
    have hzn_eq : zₙ ^ 2 - 1 = (zₙ - 1) * (zₙ + 1) := by ring
    rw [hzn_eq]
    field_simp [hQ2, hn_poly, hn2, hf2]; ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Pe hPe
  have hPeC : (Pe : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hnum_eq : gfemAyNum2D Pe Δz zₙ zₘ = (Pe : ℂ) ^ 2 * (numL + bNum * (Pe : ℂ)⁻¹) := by
    rw [gfemAyNum2D_def]; dsimp only [numL, bNum]; field_simp [hPeC]; ring
  have hden_eq : eddySysDet2D Pe zₙ zₘ =
      (Pe : ℂ) ^ 2 * (denL + bDen * (Pe : ℂ)⁻¹ + cDen * ((Pe : ℂ)⁻¹) ^ 2) := by
    rw [eddySysDet2D_def]; dsimp only [denL, bDen, cDen]; field_simp [hPeC]; ring
  rw [gfemTransfer2D_def, hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero 2 hPeC)]

end GFEMTransfer2D

/-! ### 3. Proposed Scheme Exact Elimination, `f_3 ≡ 0`, and Stability -/

section ProposedTransfer2D

/-- Transverse factor `f_3(Z_m) = (Z_m^2 - 2Z_m + 1)(Z_m^2 + 2Z_m + 1) - (Z_m^2 - 1)^2`
from the truncated 2D proposed transfer numerator. -/
def proposedF3 (zₘ : ℂ) : ℂ :=
  (zₘ ^ 2 - 2 * zₘ + 1) * (zₘ ^ 2 + 2 * zₘ + 1) - (zₘ ^ 2 - 1) ^ 2

theorem proposedF3_def (zₘ : ℂ) :
    proposedF3 zₘ = (zₘ ^ 2 - 2 * zₘ + 1) * (zₘ ^ 2 + 2 * zₘ + 1) - (zₘ ^ 2 - 1) ^ 2 := rfl

/-- **`f_3(Z_m) ≡ 0` identity**: `(Z_m - 1)^2 (Z_m + 1)^2 - (Z_m^2 - 1)^2 = 0` identically. -/
theorem proposedF3_eq_zero (zₘ : ℂ) : proposedF3 zₘ = 0 := by
  rw [proposedF3_def]; ring

/-- Factored algebraic identity `[S3][N1] - [Q1][R1] = (Z_n^2 + 4Z_n + 1)(Z_n^2 + 2Z_n + 1) f_3`. -/
theorem proposed_2dptfnm_eq (zₙ zₘ : ℂ) :
    symS3 zₙ zₘ * symN1 zₙ zₘ - symQ1 zₙ zₘ * symR1 zₙ zₘ =
      (zₙ ^ 2 + 4 * zₙ + 1) * (zₙ ^ 2 + 2 * zₙ + 1) * proposedF3 zₘ := by
  rw [symS3_eq_factor, symN1_eq_factor, symQ1_eq_factor, symR1_eq_factor, proposedF3_def]; ring

/-- Vanishing of the `O(Pe^2)` numerator combination `[S3][N1] - [Q1][R1] = 0` identically. -/
theorem symS3_mul_symN1_sub_symQ1_mul_symR1_eq_zero (zₙ zₘ : ℂ) :
    symS3 zₙ zₘ * symN1 zₙ zₘ - symQ1 zₙ zₘ * symR1 zₙ zₘ = 0 := by
  rw [proposed_2dptfnm_eq, proposedF3_eq_zero, mul_zero]

/-- Factored denominator identity
`2[S3][Q2] - 3[Q1][S2] = (Z_n^2 + 4Z_n + 1)(Z_n^2 - 1) gfemF2 Z_m`. -/
theorem proposed_2dptfdn_eq (zₙ zₘ : ℂ) :
    2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ =
      (zₙ ^ 2 + 4 * zₙ + 1) * (zₙ ^ 2 - 1) * gfemF2 zₘ :=
  commonDenPoly_factor zₙ zₘ

/-- Literal truncated asymptotic transfer expression
`(3 Δz / 2) * ([S3][N1] - [Q1][R1]) / (2[S3][Q2] - 3[Q1][S2])`. -/
noncomputable def literal2dptf1 (Δz : ℝ) (zₙ zₘ : ℂ) : ℂ :=
  (3 * (Δz : ℂ) / 2) *
    ((symS3 zₙ zₘ * symN1 zₙ zₘ - symQ1 zₙ zₘ * symR1 zₙ zₘ) /
      (2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ))

theorem literal2dptf1_def (Δz : ℝ) (zₙ zₘ : ℂ) :
    literal2dptf1 Δz zₙ zₘ = (3 * (Δz : ℂ) / 2) *
      ((symS3 zₙ zₘ * symN1 zₙ zₘ - symQ1 zₙ zₘ * symR1 zₙ zₘ) /
        (2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ)) := rfl

/-- Because `proposedF3 zₘ ≡ 0`, `literal2dptf1 Δz zₙ zₘ` vanishes identically. -/
theorem literal2dptf1_eq_zero (Δz : ℝ) (zₙ zₘ : ℂ) : literal2dptf1 Δz zₙ zₘ = 0 := by
  rw [literal2dptf1_def, symS3_mul_symN1_sub_symQ1_mul_symR1_eq_zero, zero_div, mul_zero]

/-- Exact finite-`Pe` 3×3 Cramer numerator for `A_y` in the proposed 2D scheme:
`(Pe Δz / 144) * symS1 * (symQ1 * symR1 - 2 * symS1 * symN1)`. -/
noncomputable def proposedAyNum2D (Pe Δz : ℝ) (zₙ zₘ : ℂ) : ℂ :=
  ((Pe : ℂ) * (Δz : ℂ) / 144) * symS1 zₙ zₘ *
    (symQ1 zₙ zₘ * symR1 zₙ zₘ - 2 * symS1 zₙ zₘ * symN1 zₙ zₘ)

theorem proposedAyNum2D_def (Pe Δz : ℝ) (zₙ zₘ : ℂ) :
    proposedAyNum2D Pe Δz zₙ zₘ = ((Pe : ℂ) * (Δz : ℂ) / 144) * symS1 zₙ zₘ *
      (symQ1 zₙ zₘ * symR1 zₙ zₘ - 2 * symS1 zₙ zₘ * symN1 zₙ zₘ) := rfl

/-- The exact finite-`Pe` proposed Cramer numerator preserves the double `(Z_n + 1)²` factor. -/
theorem proposedAyNum2D_eq_factor (Pe Δz : ℝ) (zₙ zₘ : ℂ) :
    proposedAyNum2D Pe Δz zₙ zₘ =
      ((Pe : ℂ) * (Δz : ℂ) / 144) * (zₙ + 1) ^ 2 * symS1 zₙ zₘ *
        (symQ1 zₙ zₘ * (zₘ ^ 2 - 1) - 2 * symS1 zₙ zₘ * (zₘ + 1) ^ 2) := by
  rw [proposedAyNum2D_def, symR1_eq_factor, symN1_eq_factor]; ring

private theorem det_updateCol_proposedRhsVec2D {Pe u_z : ℝ} (hu : u_z ≠ 0) (Δz : ℝ)
    (zₙ zₘ : ℂ) :
    ((eddySysMatrix2D Pe u_z zₙ zₘ).updateCol 1 (proposedRhsVec2D Pe u_z Δz zₙ zₘ)).det =
      proposedAyNum2D Pe Δz zₙ zₘ := by
  have huC : (u_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hkill := symS3_mul_symN1_sub_symQ1_mul_symR1_eq_zero zₙ zₘ
  rw [Matrix.det_fin_three, eddySysMatrix2D_def, proposedRhsVec2D_def, proposedAyNum2D_def]
  simp only [Matrix.updateCol_apply, Matrix.of_apply, Fin.isValue]
  push_cast
  field_simp [huC]
  linear_combination ((Pe : ℂ) ^ 2 * (Δz : ℂ) * 1296) * symQ2 zₙ zₘ * hkill

/-- Exact finite-`Pe` proposed 2D transfer function `A_y / B_x` via `3 × 3` Cramer elimination. -/
noncomputable def proposedTransfer2D (Pe Δz : ℝ) (zₙ zₘ : ℂ) : ℂ :=
  proposedAyNum2D Pe Δz zₙ zₘ / eddySysDet2D Pe zₙ zₘ

theorem proposedTransfer2D_def (Pe Δz : ℝ) (zₙ zₘ : ℂ) :
    proposedTransfer2D Pe Δz zₙ zₘ = proposedAyNum2D Pe Δz zₙ zₘ / eddySysDet2D Pe zₙ zₘ := rfl

/-- Exact Cramer transfer formula for the proposed scheme: any solution of the coupled 2D
Z-domain system with `eddySysDet2D Pe zₙ zₘ ≠ 0` and `B_x ≠ 0` satisfies
`A_y / B_x = proposedTransfer2D Pe Δz zₙ zₘ`. -/
theorem cramer_ay_proposed {Pe u_z : ℝ} (hu : u_z ≠ 0) (Δz : ℝ) {zₙ zₘ Φ A_y A_z B_x : ℂ}
    (hsys : eddySysMatrix2D Pe u_z zₙ zₘ *ᵥ ![Φ, A_y, A_z] =
      B_x • proposedRhsVec2D Pe u_z Δz zₙ zₘ)
    (hdet : eddySysDet2D Pe zₙ zₘ ≠ 0) (hBx : B_x ≠ 0) :
    A_y / B_x = proposedTransfer2D Pe Δz zₙ zₘ := by
  set M := eddySysMatrix2D Pe u_z zₙ zₘ
  have hMdet : M.det = eddySysDet2D Pe zₙ zₘ := det_eddySysMatrix2D hu zₙ zₘ
  have hcr_num : M.cramer (proposedRhsVec2D Pe u_z Δz zₙ zₘ) 1 = proposedAyNum2D Pe Δz zₙ zₘ := by
    rw [Matrix.cramer_apply]; exact det_updateCol_proposedRhsVec2D hu Δz zₙ zₘ
  have huniq : M *ᵥ (B_x • M.cramer (proposedRhsVec2D Pe u_z Δz zₙ zₘ) - M.det • ![Φ, A_y, A_z]) =
      0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hsys, Matrix.mulVec_cramer]
    simp [smul_smul, mul_comm B_x M.det]
  have hzero : B_x • M.cramer (proposedRhsVec2D Pe u_z Δz zₙ zₘ) - M.det • ![Φ, A_y, A_z] =
      0 := by
    have hinv : M⁻¹ *ᵥ (M *ᵥ
        (B_x • M.cramer (proposedRhsVec2D Pe u_z Δz zₙ zₘ) - M.det • ![Φ, A_y, A_z])) = 0 := by
      rw [huniq, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr (hMdet ▸ hdet)),
      Matrix.one_mulVec] at hinv
  have h1 := congrArg (fun v : Fin 3 → ℂ ↦ v 1) hzero
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  rw [hMdet, hcr_num] at h1
  rw [proposedTransfer2D_def, div_eq_div_iff hBx hdet]
  linear_combination -h1

/-- Evaluation of `[S1]` at `zₙ = -1`: `symS1 (-1) zₘ = zₘ^2 + 10 zₘ + 1`. -/
theorem symS1_neg_one_eq (zₘ : ℂ) : symS1 (-1) zₘ = zₘ ^ 2 + 10 * zₘ + 1 := by
  rw [symS1_def]; ring

/-- At `zₙ = -1`, `eddySysDet2D Pe (-1) zₘ = (symS1 (-1) zₘ)^3 / 27` for every `Pe : ℝ`. -/
theorem eddySysDet2D_neg_one_eq (Pe : ℝ) (zₘ : ℂ) :
    eddySysDet2D Pe (-1) zₘ = (symS1 (-1) zₘ) ^ 3 / 27 := by
  have hQ2 : symQ2 (-1) zₘ = 0 := by rw [symQ2_eq_factor]; norm_num
  have hS2 : symS2 (-1) zₘ = 0 := by rw [symS2_eq_factor]; norm_num
  rw [eddySysDet2D_def, hQ2, hS2]; ring

/-- On the transverse unit circle `‖zₘ‖ = 1`, `8 ≤ ‖symS1 (-1) zₘ‖`. -/
theorem norm_symS1_neg_one_ge_eight {zₘ : ℂ} (hm : ‖zₘ‖ = 1) : 8 ≤ ‖symS1 (-1) zₘ‖ := by
  rw [symS1_neg_one_eq, show zₘ ^ 2 + 10 * zₘ + 1 = 10 * zₘ - (-(zₘ ^ 2 + 1)) by ring]
  have htri : ‖-(zₘ ^ 2 + 1)‖ ≤ 2 := by
    rw [norm_neg]
    calc ‖zₘ ^ 2 + 1‖ ≤ ‖zₘ ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖zₘ‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hm]; norm_num
  have hrev := norm_sub_norm_le (10 * zₘ) (-(zₘ ^ 2 + 1))
  have h10 : ‖10 * zₘ‖ = 10 := by rw [norm_mul, Complex.norm_ofNat, hm, mul_one]
  linarith

/-- **Finite-`Pe` absence of oscillatory `zₙ = -1` pole on `‖zₘ‖ = 1`**:
for every `Pe : ℝ`, `Δz : ℝ`, and `‖zₘ‖ = 1`, `eddySysDet2D Pe (-1) zₘ ≠ 0` while
`proposedAyNum2D Pe Δz (-1) zₘ = 0` and `proposedTransfer2D Pe Δz (-1) zₘ = 0`. -/
theorem eddySysDet2D_neg_one_ne_zero (Pe Δz : ℝ) {zₘ : ℂ} (hm : ‖zₘ‖ = 1) :
    eddySysDet2D Pe (-1) zₘ ≠ 0 ∧ proposedAyNum2D Pe Δz (-1) zₘ = 0 ∧
      proposedTransfer2D Pe Δz (-1) zₘ = 0 := by
  have hs1 : symS1 (-1) zₘ ≠ 0 := by
    intro h0
    have := norm_symS1_neg_one_ge_eight hm
    rw [h0, norm_zero] at this
    norm_num at this
  have hdet : eddySysDet2D Pe (-1) zₘ ≠ 0 := by
    rw [eddySysDet2D_neg_one_eq]
    exact div_ne_zero (pow_ne_zero 3 hs1) (by norm_num)
  have hnum : proposedAyNum2D Pe Δz (-1) zₘ = 0 := by
    rw [proposedAyNum2D_eq_factor]; norm_num
  exact ⟨hdet, hnum, by rw [proposedTransfer2D_def, hnum, zero_div]⟩

/-- **`Z_m = 1` reduction to the 1D proposed scheme**:
when `zₘ = 1`, `symS3, symQ1, symS2, symR1` vanish and row `2` of the coupled 2D proposed
system decouples from `Φ, A_z` into
`((-1 - Pe) + 2 zₙ + (-1 + Pe) zₙ^2) A_y = (Pe Δz / 2)(zₙ + 1)^2 B_x`. -/
theorem proposed_zm_one_eq_1D (Pe u_z Δz : ℝ) (zₙ Φ A_y A_z B_x : ℂ) :
    (eddySysMatrix2D Pe u_z zₙ 1 *ᵥ ![Φ, A_y, A_z]) 2 =
        B_x * proposedRhsVec2D Pe u_z Δz zₙ 1 2 ↔
      ((-1 - (Pe : ℂ)) + 2 * zₙ + (-1 + (Pe : ℂ)) * zₙ ^ 2) * A_y =
        ((Pe : ℂ) * (Δz : ℂ) / 2) * (zₙ + 1) ^ 2 * B_x := by
  have hS1 : symS1 zₙ 1 = 3 * (zₙ - 1) ^ 2 := by rw [symS1_def]; ring
  have hQ2 : symQ2 zₙ 1 = 6 * (zₙ ^ 2 - 1) := by rw [symQ2_def]; ring
  have hQ1 : symQ1 zₙ 1 = 0 := by rw [symQ1_def]; ring
  have hN1 : symN1 zₙ 1 = 4 * (zₙ + 1) ^ 2 := by rw [symN1_def]; ring
  rw [mulVec_eddySysMatrix2D_apply, proposedRhsVec2D_def]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hQ1, hS1, hQ2, hN1]
  push_cast
  constructor <;> intro h <;> linear_combination h

end ProposedTransfer2D

/-! ### 4. Finite-Support 2D Solution and Literal Transfer Counterexample Witness -/

section Witnesses2DTransfer

private abbrev StencilAlg2D := AddMonoidAlgebra ℂ (ℤ × ℤ)

private lemma stencilApply2D_single_zero (c : (ℤ × ℤ) →₀ ℂ) (m n : ℤ) :
    stencilApply2D c (fun i j ↦ (Pi.single (0, 0) (1 : ℂ) : ℤ × ℤ → ℂ) (i, j)) m n =
      c (-m, -n) := by
  rw [stencilApply2D_apply]
  by_cases hm : (-m, -n) ∈ c.support
  · rw [Finset.sum_eq_single (-m, -n)
      (fun p _ hp ↦ by
        have hne : (m + p.1, n + p.2) ≠ (0, 0) := fun h ↦ hp (by
          simp only [Prod.mk.injEq] at h; ext <;> omega)
        simp [Pi.single_eq_of_ne hne])
      (fun h ↦ absurd hm h)]
    simp
  · rw [Finsupp.notMem_support_iff.mp hm]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hne : (m + p.1, n + p.2) ≠ (0, 0) := fun h ↦ hm (by
        have h' : p = (-m, -n) := by simp only [Prod.mk.injEq] at h; ext <;> omega
        exact h' ▸ hp)
      simp [Pi.single_eq_of_ne hne]

private lemma stencilApply2D_alg_mul (a b : StencilAlg2D) (X : ℤ → ℤ → ℂ) (m n : ℤ) :
    stencilApply2D (a * b).coeff X m n =
      stencilApply2D a.coeff (stencilApply2D b.coeff X) m n := by
  let S : Finset (ℤ × ℤ) := (a.coeff.support ×ˢ b.coeff.support).image fun q ↦ q.1 + q.2
  have hsupp : (a * b).coeff.support ⊆ S := by
    intro r hr
    by_contra hrS
    apply Finsupp.mem_support_iff.mp hr
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun p₁ hp₁ ↦ ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun p₂ hp₂ ↦ ?_
    rw [ite_eq_right]
    intro heq
    exact hrS (Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, heq⟩)
  rw [stencilApply2D_apply, Finset.sum_subset hsupp fun r _ hr ↦ by
    simp [Finsupp.notMem_support_iff.mp hr]]
  have hterm : ∀ r : ℤ × ℤ,
      (a * b).coeff r * X (m + r.1) (n + r.2) =
        ∑ p₁ ∈ a.coeff.support, ∑ p₂ ∈ b.coeff.support,
          if p₁ + p₂ = r then a.coeff p₁ * b.coeff p₂ * X (m + r.1) (n + r.2) else 0 := by
    intro r
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S) (t := b.coeff.support)]
  rw [stencilApply2D_apply]
  refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
  rw [stencilApply2D_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
  have hmem : p₁ + p₂ ∈ S :=
    Finset.mem_image.mpr ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩
  rw [Finset.sum_eq_single_of_mem (p₁ + p₂) hmem fun r _ hr ↦ ite_eq_right hr.symm,
    ite_eq_left rfl]
  simp only [Prod.fst_add, Prod.snd_add, add_assoc]; ring

private lemma stencilApply2D_alg_smul (k : ℂ) (a : StencilAlg2D) (X : ℤ → ℤ → ℂ) (m n : ℤ) :
    stencilApply2D (k • a).coeff X m n = k * stencilApply2D a.coeff X m n := by
  rw [AddMonoidAlgebra.coeff_smul, stencilApply2D_apply, stencilApply2D_apply, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul : (k • a.coeff).support ⊆ a.coeff.support)
    fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.mp hp]]
  exact Finset.sum_congr rfl fun p _ ↦ by
    change (k * a.coeff p) * X (m + p.1) (n + p.2) = _; ring

private lemma stencilApply2D_alg_add (a b : StencilAlg2D) (X : ℤ → ℤ → ℂ) :
    stencilApply2D (a + b).coeff X = stencilApply2D a.coeff X + stencilApply2D b.coeff X := by
  rw [AddMonoidAlgebra.coeff_add, stencilApply2D_add_coeff]

private lemma stencilApply2D_alg_sub (a b : StencilAlg2D) (X : ℤ → ℤ → ℂ) :
    stencilApply2D (a - b).coeff X = stencilApply2D a.coeff X - stencilApply2D b.coeff X := by
  ext m n
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, stencilApply2D_add_coeff,
    ← neg_one_smul ℂ b]
  simp only [Pi.add_apply, Pi.sub_apply, stencilApply2D_alg_smul]
  ring

private lemma stencilApply2D_alg_neg (a : StencilAlg2D) (X : ℤ → ℤ → ℂ) :
    stencilApply2D (-a).coeff X = -stencilApply2D a.coeff X := by
  rw [← zero_sub a, stencilApply2D_alg_sub, AddMonoidAlgebra.coeff_zero,
    stencilApply2D_zero_coeff, zero_sub]

private lemma zTransform2D_alg_mul (a b : StencilAlg2D) {zₙ zₘ : ℂ}
    (hzₙ : zₙ ≠ 0) (hzₘ : zₘ ≠ 0) :
    stencilSymbol2D (a * b).coeff zₙ zₘ =
      stencilSymbol2D a.coeff zₙ zₘ * stencilSymbol2D b.coeff zₙ zₘ := by
  let δ : ℤ → ℤ → ℂ := fun i j ↦ (Pi.single (0, 0) (1 : ℂ) : ℤ × ℤ → ℂ) (i, j)
  let B : ℤ → ℤ → ℂ := fun m n ↦ stencilApply2D b.coeff δ m n
  have hB : B = fun m n ↦ b.coeff (-m, -n) :=
    funext fun m ↦ funext (stencilApply2D_single_zero b.coeff m)
  have hB_fin : (Function.support (Function.uncurry fun m n ↦ b.coeff (m, n))).Finite :=
    b.coeff.support.finite_toSet.subset fun _ hp ↦ Finsupp.mem_support_iff.mpr hp
  have hBs : zTransform2DSummable B zₙ zₘ := by
    rw [hB]
    exact zTransform2DSummable_reflect_of_finite_support hB_fin zₙ zₘ
  have hAB : (fun m n ↦ stencilApply2D (a * b).coeff δ m n) = stencilApply2D a.coeff B :=
    funext fun m ↦ funext (stencilApply2D_alg_mul a b δ m)
  have hlhs : zTransform2D (fun m n ↦ stencilApply2D (a * b).coeff δ m n) zₙ zₘ =
      stencilSymbol2D (a * b).coeff zₙ zₘ := by
    rw [zTransform2D_congr fun m n ↦ stencilApply2D_single_zero (a * b).coeff m n]
    exact zTransform2D_finsupp_reflect (a * b).coeff zₙ zₘ
  have hrhs : zTransform2D (stencilApply2D a.coeff B) zₙ zₘ =
      stencilSymbol2D a.coeff zₙ zₘ * stencilSymbol2D b.coeff zₙ zₘ := by
    rw [zTransform2D_stencilApply2D a.coeff hzₙ hzₘ hBs, hB, zTransform2D_finsupp_reflect]
  rw [← hlhs, ← hrhs, hAB]

private lemma zTransform2D_alg_add (a b : StencilAlg2D) (zₙ zₘ : ℂ) :
    stencilSymbol2D (a + b).coeff zₙ zₘ =
      stencilSymbol2D a.coeff zₙ zₘ + stencilSymbol2D b.coeff zₙ zₘ := by
  rw [AddMonoidAlgebra.coeff_add, stencilSymbol2D_add]

private lemma zTransform2D_alg_smul (k : ℂ) (a : StencilAlg2D) (zₙ zₘ : ℂ) :
    stencilSymbol2D (k • a).coeff zₙ zₘ = k * stencilSymbol2D a.coeff zₙ zₘ := by
  rw [AddMonoidAlgebra.coeff_smul, stencilSymbol2D_def, stencilSymbol2D_def, Finset.mul_sum]
  rw [Finset.sum_subset (Finsupp.support_smul : (k • a.coeff).support ⊆ a.coeff.support)
    fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.mp hp]]
  exact Finset.sum_congr rfl fun p _ ↦ by
    change (k * a.coeff p) * zₙ ^ p.1 * zₘ ^ p.2 = _; ring

private lemma zTransform2D_alg_sub (a b : StencilAlg2D) (zₙ zₘ : ℂ) :
    stencilSymbol2D (a - b).coeff zₙ zₘ =
      stencilSymbol2D a.coeff zₙ zₘ - stencilSymbol2D b.coeff zₙ zₘ := by
  rw [sub_eq_add_neg, zTransform2D_alg_add, ← neg_one_smul ℂ b, zTransform2D_alg_smul]
  ring

private lemma zTransform2D_alg_neg (a : StencilAlg2D) (zₙ zₘ : ℂ) :
    stencilSymbol2D (-a).coeff zₙ zₘ = -stencilSymbol2D a.coeff zₙ zₘ := by
  rw [← zero_sub a, zTransform2D_alg_sub, AddMonoidAlgebra.coeff_zero, stencilSymbol2D_zero,
    zero_sub]

/-- **Explicit finite-support 2D Cramer solution and literal transfer counterexample witness**:
at `Pe = 2, u_z = 2, Δz = 1 / 4`, there exist finitely supported sequences `ϕ, A_y, A_z, B_x` on
`ℤ × ℤ` satisfying all three 2D coupled stencil equations everywhere on `ℤ × ℤ`, with
`zTransform2D B_x 2 2 ≠ 0`, `zTransform2D A_y 2 2 / zTransform2D B_x 2 2 = 243 / 880 ≠ 0`,
matching `proposedTransfer2D 2 (1/4) 2 2`, while the literal formula `literal2dptf1 (1/4) 2 2 = 0`
even though `2 * symS3 2 2 * symQ2 2 2 - 3 * symQ1 2 2 * symS2 2 2 = -39 ≠ 0`. -/
theorem not_literal2dptf1_eq_proposedTransfer_witness :
    let Pe : ℝ := 2
    let u_z : ℝ := 2
    let Δz : ℝ := 1 / 4
    let zₙ : ℂ := 2
    let zₘ : ℂ := 2
    ∃ ϕ A_y A_z B_x : ℤ → ℤ → ℂ,
      (Function.support (Function.uncurry ϕ)).Finite ∧
      (Function.support (Function.uncurry A_y)).Finite ∧
      (Function.support (Function.uncurry A_z)).Finite ∧
      (Function.support (Function.uncurry B_x)).Finite ∧
      (∀ n m : ℤ,
        ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q2Stencil2D ϕ n m -
          (1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_z n m = 0) ∧
      (∀ n m : ℤ,
        (1 / 3 : ℂ) * stencilApply2D s1Stencil2D ϕ n m +
          ((u_z / 4 : ℝ) : ℂ) * stencilApply2D s2Stencil2D A_y n m -
          ((u_z / 6 : ℝ) : ℂ) * stencilApply2D s3Stencil2D A_z n m =
        ((u_z * Δz / 8 : ℝ) : ℂ) * stencilApply2D r1Stencil2D B_x n m) ∧
      (∀ n m : ℤ,
        ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D ϕ n m +
          (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D A_y n m +
            ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D A_y n m) -
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D A_z n m =
        ((Pe * Δz / 8 : ℝ) : ℂ) * stencilApply2D n1Stencil2D B_x n m) ∧
      zTransform2D B_x zₙ zₘ ≠ 0 ∧
      2 * symS3 zₙ zₘ * symQ2 zₙ zₘ - 3 * symQ1 zₙ zₘ * symS2 zₙ zₘ ≠ 0 ∧
      zTransform2D A_y zₙ zₘ / zTransform2D B_x zₙ zₘ = proposedTransfer2D Pe Δz zₙ zₘ ∧
      proposedTransfer2D Pe Δz zₙ zₘ = (243 / 880 : ℂ) ∧
      literal2dptf1 Δz zₙ zₘ = 0 ∧
      literal2dptf1 Δz zₙ zₘ ≠ zTransform2D A_y zₙ zₘ / zTransform2D B_x zₙ zₘ := by
  intro Pe u_z Δz zₙ zₘ
  let toA : ((ℤ × ℤ) →₀ ℂ) → StencilAlg2D := AddMonoidAlgebra.ofCoeff
  let M_st : Matrix (Fin 3) (Fin 3) StencilAlg2D := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((Pe / (6 * u_z) : ℝ) : ℂ) • toA q2Stencil2D
    | 0, 1 => 0
    | 0, 2 => -(1 / 3 : ℂ) • toA s1Stencil2D
    | 1, 0 => (1 / 3 : ℂ) • toA s1Stencil2D
    | 1, 1 => ((u_z / 4 : ℝ) : ℂ) • toA s2Stencil2D
    | 1, 2 => -((u_z / 6 : ℝ) : ℂ) • toA s3Stencil2D
    | 2, 0 => ((Pe / (6 * u_z) : ℝ) : ℂ) • toA q1Stencil2D
    | 2, 1 => -(1 / 3 : ℂ) • toA s1Stencil2D + ((Pe / 6 : ℝ) : ℂ) • toA q2Stencil2D
    | 2, 2 => -((Pe / 6 : ℝ) : ℂ) • toA q1Stencil2D
  let rhs_st : Fin 3 → StencilAlg2D :=
    ![0, ((u_z * Δz / 8 : ℝ) : ℂ) • toA r1Stencil2D, ((Pe * Δz / 8 : ℝ) : ℂ) • toA n1Stencil2D]
  let sol_st : Fin 3 → StencilAlg2D := M_st.cramer rhs_st
  let det_st : StencilAlg2D := M_st.det
  let refl : StencilAlg2D → (ℤ → ℤ → ℂ) := fun c m n ↦ c.coeff (-m, -n)
  let δ : ℤ → ℤ → ℂ := fun i j ↦ (Pi.single (0, 0) (1 : ℂ) : ℤ × ℤ → ℂ) (i, j)
  have hs0 : ∀ c : StencilAlg2D, stencilApply2D c.coeff δ = refl c :=
    fun c ↦ funext fun x ↦ funext (stencilApply2D_single_zero c.coeff x)
  have hrow0 : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q2Stencil2D (refl (sol_st 0)) n m -
        (1 / 3 : ℂ) * stencilApply2D s1Stencil2D (refl (sol_st 2)) n m = 0 := by
    have hrow := congrArg (fun v ↦ v 0) (Matrix.mulVec_cramer M_st rhs_st)
    simp only [M_st, rhs_st, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, zero_mul, add_zero,
      mul_zero] at hrow
    intro n m
    have hap := congrArg (fun u : StencilAlg2D ↦ stencilApply2D u.coeff δ n m) hrow
    simp only [stencilApply2D_alg_add, stencilApply2D_alg_mul, stencilApply2D_alg_smul,
      AddMonoidAlgebra.coeff_zero, stencilApply2D_zero_coeff, Pi.add_apply, Pi.zero_apply] at hap
    simp only [hs0, toA] at hap
    linear_combination hap
  have hrow1 : ∀ n m : ℤ,
      (1 / 3 : ℂ) * stencilApply2D s1Stencil2D (refl (sol_st 0)) n m +
        ((u_z / 4 : ℝ) : ℂ) * stencilApply2D s2Stencil2D (refl (sol_st 1)) n m -
        ((u_z / 6 : ℝ) : ℂ) * stencilApply2D s3Stencil2D (refl (sol_st 2)) n m =
      ((u_z * Δz / 8 : ℝ) : ℂ) * stencilApply2D r1Stencil2D (refl det_st) n m := by
    have hrow := congrArg (fun v ↦ v 1) (Matrix.mulVec_cramer M_st rhs_st)
    simp only [M_st, rhs_st, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hrow
    rw [mul_comm (Matrix.det _)] at hrow
    intro n m
    have hap := congrArg (fun u : StencilAlg2D ↦ stencilApply2D u.coeff δ n m) hrow
    simp only [stencilApply2D_alg_add, stencilApply2D_alg_mul, stencilApply2D_alg_smul,
      Pi.add_apply] at hap
    simp only [hs0, toA] at hap
    linear_combination hap
  have hrow2 : ∀ n m : ℤ,
      ((Pe / (6 * u_z) : ℝ) : ℂ) * stencilApply2D q1Stencil2D (refl (sol_st 0)) n m +
        (-(1 / 3 : ℂ) * stencilApply2D s1Stencil2D (refl (sol_st 1)) n m +
          ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q2Stencil2D (refl (sol_st 1)) n m) -
        ((Pe / 6 : ℝ) : ℂ) * stencilApply2D q1Stencil2D (refl (sol_st 2)) n m =
      ((Pe * Δz / 8 : ℝ) : ℂ) * stencilApply2D n1Stencil2D (refl det_st) n m := by
    have hrow := congrArg (fun v ↦ v 2) (Matrix.mulVec_cramer M_st rhs_st)
    simp only [M_st, rhs_st, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hrow
    rw [mul_comm (Matrix.det _)] at hrow
    intro n m
    have hap := congrArg (fun u : StencilAlg2D ↦ stencilApply2D u.coeff δ n m) hrow
    simp only [stencilApply2D_alg_add, stencilApply2D_alg_mul, stencilApply2D_alg_smul,
      Pi.add_apply] at hap
    simp only [hs0, toA] at hap
    linear_combination hap
  have hfin : ∀ c : StencilAlg2D, (Function.support (Function.uncurry (refl c))).Finite := by
    intro c
    have hinj : Function.Injective (fun p : ℤ × ℤ ↦ (-p.1, -p.2)) := fun p q h ↦ by
      ext <;> simp only [Prod.mk.injEq] at h <;> omega
    exact (c.coeff.support.finite_toSet.preimage hinj.injOn).subset fun _ hp ↦
      Finsupp.mem_support_iff.mpr hp
  have hzₙ : zₙ ≠ 0 := by norm_num [zₙ]
  have hzₘ : zₘ ≠ 0 := by norm_num [zₘ]
  have hdet_val : eddySysDet2D Pe zₙ zₘ = (-9295 / 54 : ℂ) := by
    rw [eddySysDet2D_def, symS1_def, symQ2_def, symS2_def, symS3_def, symQ1_def]
    norm_num [Pe, zₙ, zₘ]
  have hBx_eval : zTransform2D (refl det_st) zₙ zₘ =
      eddySysDet2D Pe zₙ zₘ * (zₙ * zₘ)⁻¹ ^ 3 := by
    rw [show zTransform2D (refl det_st) zₙ zₘ = stencilSymbol2D det_st.coeff zₙ zₘ from
      zTransform2D_finsupp_reflect det_st.coeff zₙ zₘ]
    have hdet_eq : stencilSymbol2D det_st.coeff zₙ zₘ =
        (zₙ * zₘ)⁻¹ ^ 3 * (eddySysMatrix2D Pe u_z zₙ zₘ).det := by
      dsimp only [det_st]
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [M_st, eddySysMatrix2D_def, Matrix.of_apply, toA]
      simp only [zTransform2D_alg_sub, zTransform2D_alg_add, zTransform2D_alg_mul _ _ hzₙ hzₘ,
        zTransform2D_alg_smul, AddMonoidAlgebra.coeff_zero, stencilSymbol2D_zero]
      have hs1 : stencilSymbol2D s1Stencil2D zₙ zₘ = (zₙ * zₘ)⁻¹ * symS1 zₙ zₘ := by
        rw [← mul_stencilSymbol2D_s1 hzₙ hzₘ]; field_simp [hzₙ, hzₘ]
      have hq2 : stencilSymbol2D q2Stencil2D zₙ zₘ = (zₙ * zₘ)⁻¹ * symQ2 zₙ zₘ := by
        rw [← mul_stencilSymbol2D_q2 hzₙ hzₘ]; field_simp [hzₙ, hzₘ]
      have hs2 : stencilSymbol2D s2Stencil2D zₙ zₘ = (zₙ * zₘ)⁻¹ * symS2 zₙ zₘ := by
        rw [← mul_stencilSymbol2D_s2 hzₙ hzₘ]; field_simp [hzₙ, hzₘ]
      have hs3 : stencilSymbol2D s3Stencil2D zₙ zₘ = (zₙ * zₘ)⁻¹ * symS3 zₙ zₘ := by
        rw [← mul_stencilSymbol2D_s3 hzₙ hzₘ]; field_simp [hzₙ, hzₘ]
      have hq1 : stencilSymbol2D q1Stencil2D zₙ zₘ = (zₙ * zₘ)⁻¹ * symQ1 zₙ zₘ := by
        rw [← mul_stencilSymbol2D_q1 hzₙ hzₘ]; field_simp [hzₙ, hzₘ]
      rw [hs1, hq2, hs2, hs3, hq1]; ring
    rw [hdet_eq, det_eddySysMatrix2D (by norm_num [u_z]), mul_comm]
  have hBx_ne : zTransform2D (refl det_st) zₙ zₘ ≠ 0 := by
    rw [hBx_eval, hdet_val]; norm_num [zₙ, zₘ]
  have hdet_ne : eddySysDet2D Pe zₙ zₘ ≠ 0 := by rw [hdet_val]; norm_num
  have hratio : zTransform2D (refl (sol_st 1)) zₙ zₘ / zTransform2D (refl det_st) zₙ zₘ =
      proposedTransfer2D Pe Δz zₙ zₘ := by
    have hsys := eddySysMatrix2D_mulVec_proposed_eq Pe u_z Δz hzₙ hzₘ
      (zTransform2DSummable_of_finite_support (hfin (sol_st 0)) zₙ zₘ)
      (zTransform2DSummable_of_finite_support (hfin (sol_st 1)) zₙ zₘ)
      (zTransform2DSummable_of_finite_support (hfin (sol_st 2)) zₙ zₘ)
      (zTransform2DSummable_of_finite_support (hfin det_st) zₙ zₘ)
      hrow0 hrow1 hrow2
    exact cramer_ay_proposed (by norm_num [u_z]) Δz hsys hdet_ne hBx_ne
  have hval : proposedTransfer2D Pe Δz zₙ zₘ = (243 / 880 : ℂ) := by
    rw [proposedTransfer2D_def, proposedAyNum2D_def, hdet_val,
      symS1_def, symQ1_def, symR1_def, symN1_def]
    norm_num [Pe, Δz, zₙ, zₘ]
  refine ⟨refl (sol_st 0), refl (sol_st 1), refl (sol_st 2), refl det_st,
    hfin (sol_st 0), hfin (sol_st 1), hfin (sol_st 2), hfin det_st,
    hrow0, hrow1, hrow2, hBx_ne, ?_, hratio, hval, literal2dptf1_eq_zero Δz zₙ zₘ, ?_⟩
  · rw [symS3_def, symQ2_def, symQ1_def, symS2_def]; norm_num [zₙ, zₘ]
  · rw [literal2dptf1_eq_zero, hratio, hval]; norm_num

end Witnesses2DTransfer

end Papers.arxiv_1608_01185
