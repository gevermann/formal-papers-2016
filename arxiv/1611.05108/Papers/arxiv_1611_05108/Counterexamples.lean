/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin-Yau Tam, Pingping Zhang, "Weak log
   majorization and determinantal inequalities", arXiv:1611.05108 (v1),
   https://arxiv.org/abs/1611.05108. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_05108.WeakLogMajorization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Sharpness Witnesses for Weak Log-Majorization

This module formalizes all counterexamples and sharpness remarks of Section 2 of
`arXiv:1611.05108v1` (*"Weak log majorization and determinantal inequalities"* by Tin-Yau Tam
and Pingping Zhang):

1. **Example 2.2 (`example_2_2_nonblock_weaklyLogSubmajorizedBy_false`)**:
   explicit `4 × 4` non-block-diagonal `D > 0` where
   `λ(C_1⁻¹ D_1 ⊕ C_2⁻¹ D_2) ⊀_{w log} λ(C⁻¹ D)`.
2. **Remark 2.3 (`exists_not_logMajorizedBy_inv_mul`)**: log-majorization `≺_{log}` fails on the
   block-diagonal pair `C, D_1 ⊕ D_2` (`det(C_1⁻¹ D_1) det(C_2⁻¹ D_2) = 17/26 ≠ 1088/501`).
3. **Example 2.8 (`example_2_8_negative_exponent_false`)**: explicit `2 × 2`
   witness `C = !![3, 2; 2, 3]`, `D = I_2` refuting Theorem 2.6 for all negative exponents
   `p < 0`.
4. **Example 2.9 (`example_2_9_nonblock_det_false`)**: explicit `2 × 2` non-block-diagonal
   witness where Matic's inequality (`p = 1`) fails (`224/71 < 7/2`).
5. **Example 2.10 (Eqs. (1.4), (1.5), (2.8)) & Remark 2.11**: explicit `4 × 4` block-diagonal
   witness refuting Eq. (2.8) (`example_2_10_inv_sq_sum_false`), Eq. (1.4)
   (`example_2_10_matrixAbs_sq_false`), Eq. (1.5) (`example_2_10_symm_rpow_sq_false`), and
   singular-value weak log-majorization
   (`remark_2_11_singularValues_weaklyLogSubmajorizedBy_false`).

## Source correspondence

* `arXiv:1611.05108v1`, Section 1 (Eqs. (1.4)–(1.5)) and Section 2
  (Example 2.2, Remark 2.3, Examples 2.8–2.10, and Remark 2.11).
-/

public section

noncomputable section

open Finset Matrix NormedSpace Unitary
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_1611_05108

section RationalHelpers

private def liftRat4 (A : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℂ :=
  A.map (Rat.castHom ℂ)

private def liftRat2 (A : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.map (Rat.castHom ℂ)

private def liftRat1 (A : Matrix (Fin 1) (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℂ :=
  A.map (Rat.castHom ℂ)

private lemma isUnit_det_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    IsUnit A.det :=
  hA.isUnit.map Matrix.detMonoidHom

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hs2, Fin.zero_succAbove, h10, h11, h12, h20, h21, h22, h30, h31, h32,
    Fin.val_zero, Fin.val_one, Fin.val_two, hval3]
  ring

private lemma posDef_liftRat4 {A L : Matrix (Fin 4) (Fin 4) ℚ} {d : Fin 4 → ℚ}
    (hL_diag : ∀ i : Fin 4, L i i = 1)
    (hL_tri : ∀ i j : Fin 4, i < j → L i j = 0)
    (hd : ∀ i : Fin 4, 0 < d i)
    (hA : ∀ i j : Fin 4, A i j = ∑ k : Fin 4, L i k * d k * L j k) :
    (liftRat4 A).PosDef := by
  refine posDef_of_unitLower_mul_diag (L := liftRat4 L) (d := fun i ↦ (d i : ℝ)) ?_ ?_ ?_ ?_
  · intro i; simp [liftRat4, hL_diag i]
  · intro i j hij; simp [liftRat4, hL_tri i j hij]
  · intro i; exact Rat.cast_pos.mpr (hd i)
  · ext i j
    have hij := congrArg (fun q : ℚ ↦ (q : ℂ)) (hA i j)
    simpa [liftRat4, Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
      mul_comm, mul_assoc, mul_left_comm] using hij

private lemma posDef_liftRat4_of_table {A L : Matrix (Fin 4) (Fin 4) ℚ} {d : Fin 4 → ℚ}
    (hL : ∀ i j : Fin 4, L i j = if i = j then 1 else if i < j then 0 else L i j)
    (hd : ∀ i : Fin 4, 0 < d i)
    (hA : ∀ i j : Fin 4, A i j = ∑ k : Fin 4, L i k * d k * L j k) :
    (liftRat4 A).PosDef :=
  posDef_liftRat4
    (fun i ↦ by simpa using hL i i)
    (fun i j hij ↦ by simpa [ne_of_lt hij, hij] using hL i j)
    hd hA

private lemma posDef_liftRat2 {A L : Matrix (Fin 2) (Fin 2) ℚ} {d : Fin 2 → ℚ}
    (hL_diag : ∀ i : Fin 2, L i i = 1)
    (hL_tri : ∀ i j : Fin 2, i < j → L i j = 0)
    (hd : ∀ i : Fin 2, 0 < d i)
    (hA : ∀ i j : Fin 2, A i j = ∑ k : Fin 2, L i k * d k * L j k) :
    (liftRat2 A).PosDef := by
  refine posDef_of_unitLower_mul_diag (L := liftRat2 L) (d := fun i ↦ (d i : ℝ)) ?_ ?_ ?_ ?_
  · intro i; simp [liftRat2, hL_diag i]
  · intro i j hij; simp [liftRat2, hL_tri i j hij]
  · intro i; exact Rat.cast_pos.mpr (hd i)
  · ext i j
    have hij := congrArg (fun q : ℚ ↦ (q : ℂ)) (hA i j)
    simpa [liftRat2, Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
      mul_comm, mul_assoc, mul_left_comm] using hij

private lemma det_liftRat4 (A : Matrix (Fin 4) (Fin 4) ℚ) :
    (liftRat4 A).det = ((A.det : ℚ) : ℂ) := by
  simpa [liftRat4] using (RingHom.map_det (Rat.castHom ℂ) A).symm

private lemma det_liftRat2 (A : Matrix (Fin 2) (Fin 2) ℚ) :
    (liftRat2 A).det = ((A.det : ℚ) : ℂ) := by
  simpa [liftRat2] using (RingHom.map_det (Rat.castHom ℂ) A).symm

private lemma det_liftRat1 (A : Matrix (Fin 1) (Fin 1) ℚ) :
    (liftRat1 A).det = ((A 0 0 : ℚ) : ℂ) := by
  rw [Matrix.det_fin_one]
  rfl

private lemma liftRat4_add (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    liftRat4 (A + B) = liftRat4 A + liftRat4 B := by
  ext i j; simp [liftRat4]

private lemma liftRat4_sub (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    liftRat4 (A - B) = liftRat4 A - liftRat4 B := by
  ext i j; simp [liftRat4]

private lemma liftRat4_mul (A B : Matrix (Fin 4) (Fin 4) ℚ) :
    liftRat4 (A * B) = liftRat4 A * liftRat4 B := by
  ext i j; simp [liftRat4, Matrix.mul_apply]

private lemma liftRat4_smul (t : ℚ) (A : Matrix (Fin 4) (Fin 4) ℚ) :
    liftRat4 (t • A) = (t : ℂ) • liftRat4 A := by
  ext i j; simp [liftRat4]

private lemma liftRat2_add (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    liftRat2 (A + B) = liftRat2 A + liftRat2 B := by
  ext i j; simp [liftRat2]

private lemma liftRat2_sub (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    liftRat2 (A - B) = liftRat2 A - liftRat2 B := by
  ext i j; simp [liftRat2]

private lemma liftRat2_mul (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    liftRat2 (A * B) = liftRat2 A * liftRat2 B := by
  ext i j; simp [liftRat2, Matrix.mul_apply]

private lemma liftRat2_smul (t : ℚ) (A : Matrix (Fin 2) (Fin 2) ℚ) :
    liftRat2 (t • A) = (t : ℂ) • liftRat2 A := by
  ext i j; simp [liftRat2]

private lemma det_submatrix_finCongr2 {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    {B : Matrix (Fin 2) (Fin 2) ℚ} (hk : k = 2)
    (hAB : A = (liftRat2 B).submatrix (finCongr hk) (finCongr hk)) :
    A.det = ((B.det : ℚ) : ℂ) := by
  rw [hAB, Matrix.det_submatrix_equiv_self (finCongr hk), det_liftRat2]

end RationalHelpers

section Examples22And23

private def ex22CRat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![14, 8, 9, 8; 8, 12, 7, 7; 9, 7, 10, 8; 8, 7, 8, 8]

private def ex22DRat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![11, 12, 6, 11; 12, 16, 7, 12; 6, 7, 5, 6; 11, 12, 6, 14]

private lemma ex22C_posDef : (liftRat4 ex22CRat).PosDef :=
  posDef_liftRat4_of_table
    (L := !![1, 0, 0, 0; 4 / 7, 1, 0, 0; 9 / 14, 1 / 4, 1, 0; 4 / 7, 17 / 52, 3 / 5, 1])
    (d := ![14, 52 / 7, 15 / 4, 167 / 130])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex22CRat, Fin.sum_univ_four])

private lemma ex22D_posDef : (liftRat4 ex22DRat).PosDef :=
  posDef_liftRat4_of_table
    (L := !![1, 0, 0, 0; 12 / 11, 1, 0, 0; 6 / 11, 5 / 32, 1, 0; 1, 0, 0, 1])
    (d := ![11, 32 / 11, 53 / 32, 3])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex22DRat, Fin.sum_univ_four])

private lemma det_t_mul_sub_eq_prod {m : ℕ} {C D : Matrix (Fin m) (Fin m) ℂ}
    (hC : C.PosDef) (hX : (C⁻¹ * D).IsPosSpecDiag) (t : ℝ) :
    ((t : ℂ) • C - D).det =
      C.det * ∏ i : Fin m, ((t - eigFin hX i : ℝ) : ℂ) := by
  obtain ⟨S, d, hS, hd, hConj⟩ := hX
  have hX' : (C⁻¹ * D).IsPosSpecDiag := ⟨S, d, hS, hd, hConj⟩
  have hC_det : IsUnit C.det := isUnit_det_of_posDef hC
  have hCD_eq : C⁻¹ * D = S * Matrix.diagonal (fun i ↦ (d i : ℂ)) * S⁻¹ := hConj
  have hfact : (t : ℂ) • C - D = C * ((t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - C⁻¹ * D) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C hC_det, Matrix.one_mul]
  have hdiag_t : (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
      S * Matrix.diagonal (fun i ↦ (d i : ℂ)) * S⁻¹ =
      S * Matrix.diagonal (fun i ↦ ((t - d i : ℝ) : ℂ)) * S⁻¹ := by
    calc (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
        S * Matrix.diagonal (fun i ↦ (d i : ℂ)) * S⁻¹
        = S * ((t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) -
            Matrix.diagonal (fun i ↦ (d i : ℂ))) * S⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_nonsing_inv S hS]
      _ = S * Matrix.diagonal (fun i ↦ ((t - d i : ℝ) : ℂ)) * S⁻¹ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  conv_lhs => rw [hfact, hCD_eq, hdiag_t]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    mul_comm (S.det * (Matrix.diagonal _).det) S.det⁻¹, ← mul_assoc S.det⁻¹,
    inv_mul_cancel₀ hS.ne_zero, one_mul, Matrix.det_diagonal]
  refine congrArg (C.det * ·) ?_
  rw [eigFin_eq_of_conj_diagonal hX' hS hConj, TauCeti.decSort_eq_comp_sortDesc]
  exact (Fintype.prod_equiv (Tuple.sortDesc d) _ _ fun _ ↦ rfl).symm

private lemma four_roots_prod_lt {g₀ g₁ g₂ g₃ : ℝ}
    (hg01 : g₁ ≤ g₀) (hg12 : g₂ ≤ g₁) (hg23 : g₃ ≤ g₂) (hg1_pos : 0 < g₁)
    (hP1 : 501 * ((1 / 4 : ℝ) - g₀) * ((1 / 4 : ℝ) - g₁) *
      ((1 / 4 : ℝ) - g₂) * ((1 / 4 : ℝ) - g₃) < 0)
    (hP2 : 501 * ((1 / 2 : ℝ) - g₀) * ((1 / 2 : ℝ) - g₁) *
      ((1 / 2 : ℝ) - g₂) * ((1 / 2 : ℝ) - g₃) > 0)
    (hP3 : 501 * ((6 / 5 : ℝ) - g₀) * ((6 / 5 : ℝ) - g₁) *
      ((6 / 5 : ℝ) - g₂) * ((6 / 5 : ℝ) - g₃) < 0)
    (hP4 : 501 * ((5 : ℝ) - g₀) * ((5 : ℝ) - g₁) *
      ((5 : ℝ) - g₂) * ((5 : ℝ) - g₃) > 0) :
    g₀ * g₁ < 32 / 5 := by
  have hg2_lt : g₂ < 1 / 2 := by
    by_contra hge
    have hg2_ge : (1 / 2 : ℝ) ≤ g₂ := le_of_not_gt hge
    by_cases hg3_ge : (1 / 4 : ℝ) ≤ g₃
    · have ha : (1 / 4 : ℝ) - g₀ < 0 := by linarith
      have hb : (1 / 4 : ℝ) - g₁ < 0 := by linarith
      have hc : (1 / 4 : ℝ) - g₂ < 0 := by linarith
      have hd : (1 / 4 : ℝ) - g₃ ≤ 0 := by linarith
      have hab : 0 < 501 * ((1 / 4 : ℝ) - g₀) * ((1 / 4 : ℝ) - g₁) := by nlinarith
      have hcd : 0 ≤ ((1 / 4 : ℝ) - g₂) * ((1 / 4 : ℝ) - g₃) :=
        mul_nonneg_of_nonpos_of_nonpos hc.le hd
      have hprod : 0 ≤ 501 * ((1 / 4 : ℝ) - g₀) * ((1 / 4 : ℝ) - g₁) *
          ((1 / 4 : ℝ) - g₂) * ((1 / 4 : ℝ) - g₃) := by nlinarith
      linarith
    · have hg3_lt : g₃ < 1 / 4 := lt_of_not_ge hg3_ge
      have ha : (1 / 2 : ℝ) - g₀ ≤ 0 := by linarith
      have hb : (1 / 2 : ℝ) - g₁ ≤ 0 := by linarith
      have hc : (1 / 2 : ℝ) - g₂ ≤ 0 := by linarith
      have hd : 0 < (1 / 2 : ℝ) - g₃ := by linarith
      have hab : 0 ≤ 501 * ((1 / 2 : ℝ) - g₀) * ((1 / 2 : ℝ) - g₁) := by nlinarith
      have hcd : ((1 / 2 : ℝ) - g₂) * ((1 / 2 : ℝ) - g₃) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hd.le
      have hprod : 501 * ((1 / 2 : ℝ) - g₀) * ((1 / 2 : ℝ) - g₁) *
          ((1 / 2 : ℝ) - g₂) * ((1 / 2 : ℝ) - g₃) ≤ 0 := by nlinarith
      linarith
  have hg1_lt : g₁ < 6 / 5 := by
    by_contra hge
    have hg1_ge : (6 / 5 : ℝ) ≤ g₁ := le_of_not_gt hge
    have ha : (6 / 5 : ℝ) - g₀ ≤ 0 := by linarith
    have hb : (6 / 5 : ℝ) - g₁ ≤ 0 := by linarith
    have hc : 0 < (6 / 5 : ℝ) - g₂ := by linarith
    have hd : 0 < (6 / 5 : ℝ) - g₃ := by linarith
    have hab : 0 ≤ 501 * ((6 / 5 : ℝ) - g₀) * ((6 / 5 : ℝ) - g₁) := by nlinarith
    have hcd : 0 < ((6 / 5 : ℝ) - g₂) * ((6 / 5 : ℝ) - g₃) := mul_pos hc hd
    have hprod : 0 ≤ 501 * ((6 / 5 : ℝ) - g₀) * ((6 / 5 : ℝ) - g₁) *
        ((6 / 5 : ℝ) - g₂) * ((6 / 5 : ℝ) - g₃) := by nlinarith
    linarith
  have hg0_lt : g₀ < 5 := by
    by_contra hge
    have ha : (5 : ℝ) - g₀ ≤ 0 := by linarith
    have hb : 0 < (5 : ℝ) - g₁ := by linarith
    have hc : 0 < (5 : ℝ) - g₂ := by linarith
    have hd : 0 < (5 : ℝ) - g₃ := by linarith
    have hbc : 0 < 501 * ((5 : ℝ) - g₁) * ((5 : ℝ) - g₂) * ((5 : ℝ) - g₃) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hb) hc) hd
    have heq : 501 * ((5 : ℝ) - g₀) * ((5 : ℝ) - g₁) * ((5 : ℝ) - g₂) * ((5 : ℝ) - g₃) =
        ((5 : ℝ) - g₀) * (501 * ((5 : ℝ) - g₁) * ((5 : ℝ) - g₂) * ((5 : ℝ) - g₃)) := by ring
    have hnonpos : 501 * ((5 : ℝ) - g₀) * ((5 : ℝ) - g₁) * ((5 : ℝ) - g₂) * ((5 : ℝ) - g₃) ≤ 0 :=
      heq ▸ mul_nonpos_of_nonpos_of_nonneg ha hbc.le
    linarith
  nlinarith

/-- **Example 2.2 (`arXiv:1611.05108v1`)**:
If `D ∈ ℙ_n` is not block-diagonal (with diagonal blocks `D_j = diagBlock D m hn j ∈ ℙ_{m_j}`),
weak log-majorization `λ(C_1⁻¹ D_1 ⊕ C_2⁻¹ D_2) ≺_{w log} λ(C⁻¹ D)` can fail. -/
theorem example_2_2_nonblock_weaklyLogSubmajorizedBy_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 4)
      (C D : Matrix (Fin 4) (Fin 4) ℂ) (hC : C.PosDef) (hD : D.PosDef),
      ¬ Convex.WeaklyLogSubmajorizedBy
        (eigFin (isPosSpecDiag_directSum m hn
          (fun j ↦ posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn j)
            (diagBlock_posDef hD m hn j))))
        (eigFin (posDef_inv_mul_isPosSpecDiag hC hD)) := by
  let m : Fin 2 → ℕ := ![2, 2]
  have hn : ∑ j : Fin 2, m j = 4 := by simp [Fin.sum_univ_two, m]
  let C : Matrix (Fin 4) (Fin 4) ℂ := liftRat4 ex22CRat
  let D : Matrix (Fin 4) (Fin 4) ℂ := liftRat4 ex22DRat
  have hC : C.PosDef := ex22C_posDef
  have hD : D.PosDef := ex22D_posDef
  have hDj : ∀ j : Fin 2, (diagBlock D m hn j).PosDef := fun j ↦ diagBlock_posDef hD m hn j
  have hX : (C⁻¹ * D).IsPosSpecDiag := posDef_inv_mul_isPosSpecDiag hC hD
  refine ⟨m, hn, C, D, hC, hD, fun hlog ↦ ?_⟩
  let C₀Rat : Matrix (Fin 2) (Fin 2) ℚ := !![14, 8; 8, 12]
  let D₀Rat : Matrix (Fin 2) (Fin 2) ℚ := !![11, 12; 12, 16]
  let C₁Rat : Matrix (Fin 2) (Fin 2) ℚ := !![10, 8; 8, 8]
  let D₁Rat : Matrix (Fin 2) (Fin 2) ℚ := !![5, 6; 6, 14]
  have hm0 : m 0 = 2 := rfl
  have hm1 : m 1 = 2 := rfl
  have hC₀_eq : diagBlock C m hn 0 = (liftRat2 C₀Rat).submatrix (finCongr hm0) (finCongr hm0) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD₀_eq : diagBlock D m hn 0 = (liftRat2 D₀Rat).submatrix (finCongr hm0) (finCongr hm0) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hC₁_eq : diagBlock C m hn 1 = (liftRat2 C₁Rat).submatrix (finCongr hm1) (finCongr hm1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD₁_eq : diagBlock D m hn 1 = (liftRat2 D₁Rat).submatrix (finCongr hm1) (finCongr hm1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  let hX₀ : ((diagBlock C m hn 0)⁻¹ * diagBlock D m hn 0).IsPosSpecDiag :=
    posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn 0) (hDj 0)
  let hX₁ : ((diagBlock C m hn 1)⁻¹ * diagBlock D m hn 1).IsPosSpecDiag :=
    posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn 1) (hDj 1)
  let i00 : Fin (m 0) := finCongr hm0.symm 0
  let i01 : Fin (m 0) := finCongr hm0.symm 1
  have hX₀_prod : (4 / 3 - eigFin hX₀ i00) * (4 / 3 - eigFin hX₀ i01) < 0 := by
    have hdet_lhs := det_t_mul_sub_eq_prod (diagBlock_posDef hC m hn 0) hX₀ (4 / 3)
    have hC₀_det : (diagBlock C m hn 0).det = ((104 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm0 hC₀_eq]
      norm_num [Matrix.det_fin_two, C₀Rat]
    have hval_det : (((4 / 3 : ℝ) : ℂ) • diagBlock C m hn 0 - diagBlock D m hn 0).det =
        (((-16 / 9 : ℚ) : ℂ)) := by
      have hsub : ((4 / 3 : ℝ) : ℂ) • diagBlock C m hn 0 - diagBlock D m hn 0 =
          (liftRat2 ((4 / 3 : ℚ) • C₀Rat - D₀Rat)).submatrix (finCongr hm0) (finCongr hm0) := by
        ext a b
        rw [hC₀_eq, hD₀_eq]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          smul_eq_mul, liftRat2]
        generalize finCongr hm0 a = ia
        generalize finCongr hm0 b = ib
        fin_cases ia <;> fin_cases ib <;> norm_num [C₀Rat, D₀Rat]
      rw [det_submatrix_finCongr2 hm0 hsub, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [C₀Rat, D₀Rat]
    have hprod2 : (∏ i : Fin (m 0), ((4 / 3 - eigFin hX₀ i : ℝ) : ℂ)) =
        (((4 / 3 - eigFin hX₀ i00 : ℝ) : ℂ) * ((4 / 3 - eigFin hX₀ i01 : ℝ) : ℂ)) := by
      have hp := Fintype.prod_equiv (finCongr hm0)
        (fun i : Fin (m 0) ↦ ((4 / 3 - eigFin hX₀ i : ℝ) : ℂ))
        (fun j : Fin 2 ↦ ((4 / 3 - eigFin hX₀ (finCongr hm0.symm j) : ℝ) : ℂ))
        (fun i ↦ by simp)
      rw [hp, Fin.prod_univ_two]
    rw [hC₀_det, hval_det, hprod2, Complex.ext_iff] at hdet_lhs
    have hre := hdet_lhs.1
    simp only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    push_cast at hre
    linarith
  have hμ₀_gt : (4 / 3 : ℝ) < eigFin hX₀ i00 := by
    have hle : eigFin hX₀ i01 ≤ eigFin hX₀ i00 :=
      eigFin_antitone hX₀ (Nat.zero_le 1)
    by_contra hle43
    have ha : (4 / 3 : ℝ) - eigFin hX₀ i00 ≥ 0 := by linarith
    have hb : (4 / 3 : ℝ) - eigFin hX₀ i01 ≥ 0 := by linarith
    linarith [mul_nonneg ha hb]
  have hμ₀_lt2 : eigFin hX₀ i00 < 2 := by
    have hdet_lhs := det_t_mul_sub_eq_prod (diagBlock_posDef hC m hn 0) hX₀ 2
    have hC₀_det : (diagBlock C m hn 0).det = ((104 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm0 hC₀_eq]
      norm_num [Matrix.det_fin_two, C₀Rat]
    have hval_det : (((2 : ℝ) : ℂ) • diagBlock C m hn 0 - diagBlock D m hn 0).det =
        (((120 : ℚ) : ℂ)) := by
      have hsub : ((2 : ℝ) : ℂ) • diagBlock C m hn 0 - diagBlock D m hn 0 =
          (liftRat2 ((2 : ℚ) • C₀Rat - D₀Rat)).submatrix (finCongr hm0) (finCongr hm0) := by
        ext a b
        rw [hC₀_eq, hD₀_eq]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          smul_eq_mul, liftRat2]
        generalize finCongr hm0 a = ia
        generalize finCongr hm0 b = ib
        fin_cases ia <;> fin_cases ib <;> norm_num [C₀Rat, D₀Rat]
      rw [det_submatrix_finCongr2 hm0 hsub, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [C₀Rat, D₀Rat]
    have hprod2 : (∏ i : Fin (m 0), ((2 - eigFin hX₀ i : ℝ) : ℂ)) =
        (((2 - eigFin hX₀ i00 : ℝ) : ℂ) * ((2 - eigFin hX₀ i01 : ℝ) : ℂ)) := by
      have hp := Fintype.prod_equiv (finCongr hm0)
        (fun i : Fin (m 0) ↦ ((2 - eigFin hX₀ i : ℝ) : ℂ))
        (fun j : Fin 2 ↦ ((2 - eigFin hX₀ (finCongr hm0.symm j) : ℝ) : ℂ))
        (fun i ↦ by simp)
      rw [hp, Fin.prod_univ_two]
    rw [hC₀_det, hval_det, hprod2, Complex.ext_iff] at hdet_lhs
    have hre := hdet_lhs.1
    simp only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    push_cast at hre
    have hi01_lt : eigFin hX₀ i01 < 4 / 3 := by
      by_contra hge
      have ha : (4 / 3 : ℝ) - eigFin hX₀ i00 < 0 := by linarith
      have hb : (4 / 3 : ℝ) - eigFin hX₀ i01 ≤ 0 := by linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos ha.le hb]
    have hpos_prod : 0 < (2 - eigFin hX₀ i00) * (2 - eigFin hX₀ i01) := by linarith
    by_contra hge2
    have ha : 2 - eigFin hX₀ i00 ≤ 0 := by linarith
    have hb : 0 < 2 - eigFin hX₀ i01 := by linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg ha hb.le]
  let i10 : Fin (m 1) := finCongr hm1.symm 0
  let i11 : Fin (m 1) := finCongr hm1.symm 1
  have hX₁_prod : (24 / 5 - eigFin hX₁ i10) * (24 / 5 - eigFin hX₁ i11) < 0 := by
    have hdet_lhs := det_t_mul_sub_eq_prod (diagBlock_posDef hC m hn 1) hX₁ (24 / 5)
    have hC₁_det : (diagBlock C m hn 1).det = ((16 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm1 hC₁_eq]
      norm_num [Matrix.det_fin_two, C₁Rat]
    have hval_det : (((24 / 5 : ℝ) : ℂ) • diagBlock C m hn 1 - diagBlock D m hn 1).det =
        (((-14 / 25 : ℚ) : ℂ)) := by
      have hsub : ((24 / 5 : ℝ) : ℂ) • diagBlock C m hn 1 - diagBlock D m hn 1 =
          (liftRat2 ((24 / 5 : ℚ) • C₁Rat - D₁Rat)).submatrix (finCongr hm1) (finCongr hm1) := by
        ext a b
        rw [hC₁_eq, hD₁_eq]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
          smul_eq_mul, liftRat2]
        generalize finCongr hm1 a = ia
        generalize finCongr hm1 b = ib
        fin_cases ia <;> fin_cases ib <;> norm_num [C₁Rat, D₁Rat]
      rw [det_submatrix_finCongr2 hm1 hsub, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [C₁Rat, D₁Rat]
    have hprod2 : (∏ i : Fin (m 1), ((24 / 5 - eigFin hX₁ i : ℝ) : ℂ)) =
        (((24 / 5 - eigFin hX₁ i10 : ℝ) : ℂ) * ((24 / 5 - eigFin hX₁ i11 : ℝ) : ℂ)) := by
      have hp := Fintype.prod_equiv (finCongr hm1)
        (fun i : Fin (m 1) ↦ ((24 / 5 - eigFin hX₁ i : ℝ) : ℂ))
        (fun j : Fin 2 ↦ ((24 / 5 - eigFin hX₁ (finCongr hm1.symm j) : ℝ) : ℂ))
        (fun i ↦ by simp)
      rw [hp, Fin.prod_univ_two]
    rw [hC₁_det, hval_det, hprod2, Complex.ext_iff] at hdet_lhs
    have hre := hdet_lhs.1
    simp only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    push_cast at hre
    linarith
  have hν₀_gt : (24 / 5 : ℝ) < eigFin hX₁ i10 := by
    have hle : eigFin hX₁ i11 ≤ eigFin hX₁ i10 :=
      eigFin_antitone hX₁ (Nat.zero_le 1)
    by_contra hle24
    have ha : (24 / 5 : ℝ) - eigFin hX₁ i10 ≥ 0 := by linarith
    have hb : (24 / 5 : ℝ) - eigFin hX₁ i11 ≥ 0 := by linarith
    linarith [mul_nonneg ha hb]
  have hsign : ∀ (t qval : ℚ),
      ((t : ℚ) • ex22CRat - ex22DRat).det = qval →
      501 * ((t : ℝ) - eigFin hX 0) * ((t : ℝ) - eigFin hX 1) *
        ((t : ℝ) - eigFin hX 2) * ((t : ℝ) - eigFin hX 3) = (qval : ℝ) := by
    intro t qval hdet_q
    have hdet_lhs := det_t_mul_sub_eq_prod hC hX (t : ℝ)
    have hC_det : C.det = ((501 : ℚ) : ℂ) := by
      dsimp only [C]; rw [det_liftRat4, det_fin_four]
      norm_num [ex22CRat]
    have hval_det : (((t : ℝ) : ℂ) • C - D).det = ((qval : ℚ) : ℂ) := by
      dsimp only [C, D]
      have hrat : (((t : ℝ) : ℂ)) = (t : ℂ) := by push_cast; rfl
      rw [hrat, ← liftRat4_smul, ← liftRat4_sub, det_liftRat4, hdet_q]
    rw [hC_det, hval_det, Fin.prod_univ_four, Complex.ext_iff] at hdet_lhs
    have hre := hdet_lhs.1
    simp only [← Complex.ofReal_ratCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    push_cast at hre
    linarith
  have hP1 : 501 * ((1 / 4 : ℝ) - eigFin hX 0) * ((1 / 4 : ℝ) - eigFin hX 1) *
      ((1 / 4 : ℝ) - eigFin hX 2) * ((1 / 4 : ℝ) - eigFin hX 3) < 0 := by
    have heq := hsign (1 / 4) (-3299 / 256) (by
      rw [det_fin_four]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [ex22CRat, ex22DRat])
    linarith
  have hP2 : 501 * ((1 / 2 : ℝ) - eigFin hX 0) * ((1 / 2 : ℝ) - eigFin hX 1) *
      ((1 / 2 : ℝ) - eigFin hX 2) * ((1 / 2 : ℝ) - eigFin hX 3) > 0 := by
    have heq := hsign (1 / 2) (1009 / 16) (by
      rw [det_fin_four]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [ex22CRat, ex22DRat])
    linarith
  have hP3 : 501 * ((6 / 5 : ℝ) - eigFin hX 0) * ((6 / 5 : ℝ) - eigFin hX 1) *
      ((6 / 5 : ℝ) - eigFin hX 2) * ((6 / 5 : ℝ) - eigFin hX 3) < 0 := by
    have heq := hsign (6 / 5) (-135309 / 625) (by
      rw [det_fin_four]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [ex22CRat, ex22DRat])
    linarith
  have hP4 : 501 * ((5 : ℝ) - eigFin hX 0) * ((5 : ℝ) - eigFin hX 1) *
      ((5 : ℝ) - eigFin hX 2) * ((5 : ℝ) - eigFin hX 3) > 0 := by
    have heq := hsign 5 4774 (by
      rw [det_fin_four]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      norm_num [ex22CRat, ex22DRat])
    linarith
  have hg_prod_lt : eigFin hX 0 * eigFin hX 1 < 32 / 5 :=
    four_roots_prod_lt
      (eigFin_antitone hX (by decide : (0 : Fin 4) ≤ 1))
      (eigFin_antitone hX (by decide : (1 : Fin 4) ≤ 2))
      (eigFin_antitone hX (by decide : (2 : Fin 4) ≤ 3))
      (eigFin_pos hX 1) hP1 hP2 hP3 hP4
  have hk2 := hlog.prod_le 2
  set hBlk := isPosSpecDiag_directSum m hn
    (fun j ↦ posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn j) (hDj j))
  rw [TauCeti.decSort_eq_self_of_antitone (eigFin_antitone hBlk),
    TauCeti.decSort_eq_self_of_antitone (eigFin_antitone hX),
    Convex.prefixProd_def, Convex.prefixProd_def] at hk2
  have hfilt2 : (univ.filter fun i : Fin 4 ↦ i.val < 2) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [hfilt2, Finset.prod_pair (by decide), Finset.prod_pair (by decide)] at hk2
  have hBlk_prod : 32 / 5 < eigFin hBlk 0 * eigFin hBlk 1 := by
    have hX₀' : ((diagBlock C m hn 0)⁻¹ * diagBlock D m hn 0).IsPosSpecDiag := hX₀
    have hX₁' : ((diagBlock C m hn 1)⁻¹ * diagBlock D m hn 1).IsPosSpecDiag := hX₁
    rcases hX₀' with ⟨S₀, d₀, hS₀, hd₀, hEq₀⟩
    rcases hX₁' with ⟨S₁, d₁, hS₁, hd₁, hEq₁⟩
    let dSum : Fin 4 → ℝ := ![d₀ i00, d₀ i01, d₁ i10, d₁ i11]
    let SFamily : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ :=
      fun j ↦ match j with
        | ⟨0, _⟩ => S₀
        | ⟨1, _⟩ => S₁
    let SInvFamily : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ :=
      fun j ↦ match j with
        | ⟨0, _⟩ => S₀⁻¹
        | ⟨1, _⟩ => S₁⁻¹
    have hBlk_eig_eq : eigFin hBlk = TauCeti.decSort dSum := by
      let SSum : Matrix (Fin 4) (Fin 4) ℂ := directSum m hn SFamily
      have hSSum : IsUnit SSum.det := by
        rw [det_directSum, Fin.prod_univ_two]
        exact hS₀.mul hS₁
      have hEqSum : directSum m hn
          (fun j ↦ (diagBlock C m hn j)⁻¹ * diagBlock D m hn j) =
          SSum * Matrix.diagonal (fun i ↦ (dSum i : ℂ)) * SSum⁻¹ := by
        have hSinv : SSum⁻¹ = directSum m hn SInvFamily := by
          rw [directSum_inv m hn SFamily (fun j ↦ by fin_cases j <;> assumption)]
          congr 1; funext j; fin_cases j <;> rfl
        rw [hSinv]
        have hs0 : (blockEquiv m hn).symm 0 = ⟨0, i00⟩ :=
          (blockEquiv m hn).symm_apply_eq.mpr rfl
        have hs1 : (blockEquiv m hn).symm 1 = ⟨0, i01⟩ :=
          (blockEquiv m hn).symm_apply_eq.mpr rfl
        have hs2 : (blockEquiv m hn).symm 2 = ⟨1, i10⟩ :=
          (blockEquiv m hn).symm_apply_eq.mpr rfl
        have hs3 : (blockEquiv m hn).symm 3 = ⟨1, i11⟩ :=
          (blockEquiv m hn).symm_apply_eq.mpr rfl
        let diagFamily : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ :=
          fun j ↦ match j with
            | ⟨0, _⟩ => Matrix.diagonal (fun i ↦ (d₀ i : ℂ))
            | ⟨1, _⟩ => Matrix.diagonal (fun i ↦ (d₁ i : ℂ))
        have hi0_ne : i00 ≠ i01 := Fin.ne_of_val_ne (Nat.zero_ne_add_one 0)
        have hi1_ne : i10 ≠ i11 := Fin.ne_of_val_ne (Nat.zero_ne_add_one 0)
        have hdiag : Matrix.diagonal (fun i ↦ (dSum i : ℂ)) =
            directSum m hn diagFamily := by
          rw [directSum_def]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [dSum, hs0, hs1, hs2, hs3, diagFamily, Matrix.blockDiagonal'_apply,
              hi0_ne, hi0_ne.symm, hi1_ne, hi1_ne.symm]
        rw [hdiag, ← directSum_mul, ← directSum_mul]
        congr 1; funext j
        fin_cases j
        · exact hEq₀
        · exact hEq₁
      exact eigFin_eq_of_conj_diagonal hBlk hSSum hEqSum
    have hX₀_eig : eigFin hX₀ = TauCeti.decSort d₀ :=
      eigFin_eq_of_conj_diagonal hX₀ hS₀ hEq₀
    have hX₁_eig : eigFin hX₁ = TauCeti.decSort d₁ :=
      eigFin_eq_of_conj_diagonal hX₁ hS₁ hEq₁
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort dSum
    have hmem : ∀ r : Fin 4, dSum r ∈ ({eigFin hBlk 0, eigFin hBlk 1,
        eigFin hBlk 2, eigFin hBlk 3} : Finset ℝ) := fun r ↦ by
      have h1 : dSum r = eigFin hBlk (σ⁻¹ r) := by
        rw [hBlk_eig_eq, hσ]; simp
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ⁻¹ r = k := ⟨σ⁻¹ r, rfl⟩
      rw [h1, hk]
      fin_cases k <;> simp
    have hmem_max : ∀ {a b : ℝ},
        a ∈ ({eigFin hBlk 0, eigFin hBlk 1, eigFin hBlk 2, eigFin hBlk 3} : Finset ℝ) →
        b ∈ ({eigFin hBlk 0, eigFin hBlk 1, eigFin hBlk 2, eigFin hBlk 3} : Finset ℝ) →
        a ≠ b → min a b ≤ eigFin hBlk 1 := by
      intro a b ha hb hab
      have h01 := eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 1)
      have h12 := eigFin_antitone hBlk (by decide : (1 : Fin 4) ≤ 2)
      have h13 := eigFin_antitone hBlk (by decide : (1 : Fin 4) ≤ 3)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact le_trans (min_le_right _ _) le_rfl
      · exact le_trans (min_le_right _ _) h12
      · exact le_trans (min_le_right _ _) h13
      · exact le_trans (min_le_left _ _) le_rfl
      · exact absurd rfl hab
      · exact le_trans (min_le_left _ _) le_rfl
      · exact le_trans (min_le_left _ _) le_rfl
      · exact le_trans (min_le_left _ _) h12
      · exact le_trans (min_le_left _ _) h12
      · exact absurd rfl hab
      · exact le_trans (min_le_left _ _) h12
      · exact le_trans (min_le_left _ _) h13
      · exact le_trans (min_le_left _ _) h13
      · exact le_trans (min_le_right _ _) h12
      · exact absurd rfl hab
    have hex₀ : ∃ idx₀ : Fin (m 0), eigFin hX₀ i00 = d₀ idx₀ := by
      obtain ⟨τ₀, hτ₀⟩ := TauCeti.exists_perm_decSort d₀
      refine ⟨τ₀ i00, ?_⟩
      rw [hX₀_eig, hτ₀]
      rfl
    have hex₁ : ∃ idx₁ : Fin (m 1), eigFin hX₁ i10 = d₁ idx₁ := by
      obtain ⟨τ₁, hτ₁⟩ := TauCeti.exists_perm_decSort d₁
      refine ⟨τ₁ i10, ?_⟩
      rw [hX₁_eig, hτ₁]
      rfl
    obtain ⟨idx₀, hidx₀⟩ := hex₀
    obtain ⟨idx₁, hidx₁⟩ := hex₁
    set a := eigFin hX₀ i00
    set b := eigFin hX₁ i10
    have ha_mem : a ∈ ({eigFin hBlk 0, eigFin hBlk 1,
        eigFin hBlk 2, eigFin hBlk 3} : Finset ℝ) := by
      have ha_eq : a = d₀ idx₀ := hidx₀
      have hidx_eq : idx₀ = finCongr hm0.symm (finCongr hm0 idx₀) :=
        ((finCongr hm0).symm_apply_apply idx₀).symm
      rw [ha_eq, hidx_eq]
      generalize finCongr hm0 idx₀ = k₀
      fin_cases k₀
      · simpa [dSum, i00] using hmem 0
      · simpa [dSum, i01] using hmem 1
    have hb_mem : b ∈ ({eigFin hBlk 0, eigFin hBlk 1,
        eigFin hBlk 2, eigFin hBlk 3} : Finset ℝ) := by
      have hb_eq : b = d₁ idx₁ := hidx₁
      have hidx_eq : idx₁ = finCongr hm1.symm (finCongr hm1 idx₁) :=
        ((finCongr hm1).symm_apply_apply idx₁).symm
      rw [hb_eq, hidx_eq]
      generalize finCongr hm1 idx₁ = k₁
      fin_cases k₁
      · simpa [dSum, i10] using hmem 2
      · simpa [dSum, i11] using hmem 3
    have hab_ne : a ≠ b := by linarith
    have hb1_le : min a b ≤ eigFin hBlk 1 := hmem_max ha_mem hb_mem hab_ne
    have hmax_le : max a b ≤ eigFin hBlk 0 := by
      rcases max_choice a b with hmax | hmax <;> rw [hmax]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with ha0 | ha1 | ha2 | ha3
        · rw [ha0]
        · rw [ha1]; exact eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 1)
        · rw [ha2]; exact eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 2)
        · rw [ha3]; exact eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 3)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with hb0 | hb1 | hb2 | hb3
        · rw [hb0]
        · rw [hb1]; exact eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 1)
        · rw [hb2]; exact eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 2)
        · rw [hb3]; exact eigFin_antitone hBlk (by decide : (0 : Fin 4) ≤ 3)
    have hprod_ab : 32 / 5 < a * b := by nlinarith
    have hprod_mm : a * b = max a b * min a b := (max_mul_min a b).symm
    have hmin_pos : 0 < min a b := lt_min (by linarith) (by linarith)
    have hprod_le : a * b ≤ eigFin hBlk 0 * eigFin hBlk 1 := by
      rw [hprod_mm]
      exact mul_le_mul hmax_le hb1_le hmin_pos.le
        (le_trans (le_max_of_le_left (by linarith)) hmax_le)
    linarith
  linarith

/-- **Remark 2.3 (`arXiv:1611.05108v1`)**:
Even when `D = D_1 ⊕ D_2` IS block-diagonal (so Theorem 2.1 holds), strong log-majorization
`λ(C_1⁻¹ D_1 ⊕ C_2⁻¹ D_2) ≺_{log} λ(C⁻¹ D)` can fail because
`det(C_1⁻¹ D_1) det(C_2⁻¹ D_2) = 17/26 ≠ 1088/501 = det(C⁻¹ D)`. -/
theorem exists_not_logMajorizedBy_inv_mul :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 4)
      (C : Matrix (Fin 4) (Fin 4) ℂ) (hC : C.PosDef)
      (D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ) (hD : ∀ j : Fin 2, (D j).PosDef),
      ¬ Convex.LogMajorizedBy
        (eigFin (directSum_inv_mul_isPosSpecDiag m hn hC hD))
        (eigFin (inv_mul_directSum_isPosSpecDiag m hn hC hD)) := by
  let m : Fin 2 → ℕ := ![2, 2]
  have hn : ∑ j : Fin 2, m j = 4 := by simp [Fin.sum_univ_two, m]
  let C : Matrix (Fin 4) (Fin 4) ℂ := liftRat4 ex22CRat
  let D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ :=
    fun j ↦ diagBlock (liftRat4 ex22DRat) m hn j
  have hC : C.PosDef := ex22C_posDef
  have hD : ∀ j : Fin 2, (D j).PosDef := fun j ↦ diagBlock_posDef ex22D_posDef m hn j
  refine ⟨m, hn, C, hC, D, hD, fun hlog ↦ ?_⟩
  rw [Convex.logMajorizedBy_def] at hlog
  have hprodC := congrArg (fun r : ℝ ↦ (r : ℂ)) hlog.2
  push_cast at hprodC
  rw [← det_eq_prod_eigFin (directSum_inv_mul_isPosSpecDiag m hn hC hD),
    ← det_eq_prod_eigFin (inv_mul_directSum_isPosSpecDiag m hn hC hD),
    det_directSum m hn, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hprodC
  have hm0 : m 0 = 2 := rfl
  have hm1 : m 1 = 2 := rfl
  have hlhs_val : (∏ j : Fin 2, ((diagBlock C m hn j)⁻¹ * D j).det) = ((17 / 26 : ℚ) : ℂ) := by
    rw [Fin.prod_univ_two, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have hC0 : (diagBlock C m hn 0).det = ((104 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 (B := !![14, 8; 8, 12]) hm0 (by
        ext i j; fin_cases i <;> fin_cases j <;> rfl)]
      norm_num [Matrix.det_fin_two]
    have hD0 : (D 0).det = ((32 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 (B := !![11, 12; 12, 16]) hm0 (by
        ext i j; fin_cases i <;> fin_cases j <;> rfl)]
      norm_num [Matrix.det_fin_two]
    have hC1 : (diagBlock C m hn 1).det = ((16 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 (B := !![10, 8; 8, 8]) hm1 (by
        ext i j; fin_cases i <;> fin_cases j <;> rfl)]
      norm_num [Matrix.det_fin_two]
    have hD1 : (D 1).det = ((34 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 (B := !![5, 6; 6, 14]) hm1 (by
        ext i j; fin_cases i <;> fin_cases j <;> rfl)]
      norm_num [Matrix.det_fin_two]
    rw [hC0, hD0, hC1, hD1]
    norm_num
  have hrhs_val : C.det⁻¹ * (directSum m hn D).det = ((1088 / 501 : ℚ) : ℂ) := by
    have hC_det : C.det = ((501 : ℚ) : ℂ) := by
      dsimp only [C]; rw [det_liftRat4, det_fin_four]
      norm_num [ex22CRat]
    have hD_det : (directSum m hn D).det = ((1088 : ℚ) : ℂ) := by
      rw [det_directSum m hn, Fin.prod_univ_two]
      have hD0 : (D 0).det = ((32 : ℚ) : ℂ) := by
        rw [det_submatrix_finCongr2 (B := !![11, 12; 12, 16]) hm0 (by
          ext i j; fin_cases i <;> fin_cases j <;> rfl)]
        norm_num [Matrix.det_fin_two]
      have hD1 : (D 1).det = ((34 : ℚ) : ℂ) := by
        rw [det_submatrix_finCongr2 (B := !![5, 6; 6, 14]) hm1 (by
          ext i j; fin_cases i <;> fin_cases j <;> rfl)]
        norm_num [Matrix.det_fin_two]
      rw [hD0, hD1]
      norm_num
    rw [hC_det, hD_det]
    norm_num
  rw [hlhs_val, hrhs_val] at hprodC
  norm_num at hprodC

end Examples22And23

section Examples28And29

/-- **Example 2.8 (`arXiv:1611.05108v1`)**:
Theorem 2.6 fails for every negative exponent `p < 0`, as witnessed by
`C = !![3, 2; 2, 3]` and `D = I_2` (`n = 2`, `m = ![1, 1]`). -/
theorem example_2_8_negative_exponent_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 2)
      (C : Matrix (Fin 2) (Fin 2) ℂ) (_hC : C.PosDef)
      (D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ) (_hD : ∀ j : Fin 2, (D j).PosDef),
      ∀ {p : ℝ}, p < 0 →
        (1 + Matrix.hyperbolicPow (C⁻¹ * directSum m hn D) p).det <
          ∏ j : Fin 2, (1 + Matrix.hyperbolicPow ((diagBlock C m hn j)⁻¹ * D j) p).det := by
  let m : Fin 2 → ℕ := ![1, 1]
  have hn : ∑ j : Fin 2, m j = 2 := by simp [Fin.sum_univ_two, m]
  let CRat : Matrix (Fin 2) (Fin 2) ℚ := !![3, 2; 2, 3]
  let C : Matrix (Fin 2) (Fin 2) ℂ := liftRat2 CRat
  have hC : C.PosDef := by
    refine posDef_liftRat2 (L := !![1, 0; 2 / 3, 1]) (d := ![3, 5 / 3])
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num) ?_
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CRat, Fin.sum_univ_two]
  let D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ := fun _ ↦ 1
  have hD : ∀ j : Fin 2, (D j).PosDef := fun _ ↦ Matrix.PosDef.one
  refine ⟨m, hn, C, hC, D, hD, fun {p} hp ↦ ?_⟩
  let q : ℝ := -p
  have hq : 0 < q := neg_pos.mpr hp
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
  have hS : IsUnit S.det := by
    have hdet : S.det = (-2 : ℂ) := by norm_num [Matrix.det_fin_two, S]
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  have hSinv : S⁻¹ = !![(1 / 2 : ℂ), 1 / 2; 1 / 2, -1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let dFull : Fin 2 → ℝ := ![(5 : ℝ)⁻¹, 1]
  have hdFull : ∀ i : Fin 2, 0 < dFull i := fun i ↦ by fin_cases i <;> norm_num [dFull]
  have hXfull_eq : C⁻¹ * directSum m hn D =
      S * Matrix.diagonal (fun i ↦ (dFull i : ℂ)) * S⁻¹ := by
    rw [directSum_one m hn, Matrix.mul_one]
    refine Matrix.inv_eq_left_inv ?_
    rw [hSinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, CRat, liftRat2, S, dFull, Matrix.mul_apply, Matrix.vecMul,
        Matrix.diagonal_apply, Matrix.vecHead, Matrix.vecTail,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.sum_univ_two] <;> norm_num
  have hXfull_hyp : (C⁻¹ * directSum m hn D).IsPosSpecDiag :=
    ⟨S, dFull, hS, hdFull, hXfull_eq⟩
  have hrhs_det : (1 + Matrix.hyperbolicPow (C⁻¹ * directSum m hn D) p).det =
      ((2 + 2 * (5 : ℝ) ^ q : ℝ) : ℂ) := by
    rw [hXfull_hyp.hyperbolicPow_eq_conj_diagonal hS hdFull hXfull_eq p]
    have hsum : (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        S * Matrix.diagonal (fun i ↦ ((dFull i ^ p : ℝ) : ℂ)) * S⁻¹ =
        S * Matrix.diagonal (fun i ↦ ((1 + dFull i ^ p : ℝ) : ℂ)) * S⁻¹ := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          S * Matrix.diagonal (fun i ↦ ((dFull i ^ p : ℝ) : ℂ)) * S⁻¹
          = S * ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
              Matrix.diagonal (fun i ↦ ((dFull i ^ p : ℝ) : ℂ))) * S⁻¹ := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_nonsing_inv S hS]
        _ = S * Matrix.diagonal (fun i ↦ ((1 + dFull i ^ p : ℝ) : ℂ)) * S⁻¹ := by
            congr 2
            ext i j
            by_cases hij : i = j <;> simp [hij]
    have hdet_eq : ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
        S * Matrix.diagonal (fun i ↦ ((dFull i ^ p : ℝ) : ℂ)) * S⁻¹).det =
        ((2 + 2 * (5 : ℝ) ^ q : ℝ) : ℂ) := by
      rw [hsum, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
        mul_comm (S.det * (Matrix.diagonal _).det) S.det⁻¹, ← mul_assoc,
        inv_mul_cancel₀ hS.ne_zero, one_mul, Matrix.det_diagonal, Fin.prod_univ_two]
      have h5p : dFull 0 ^ p = (5 : ℝ) ^ q := by
        dsimp only [dFull]
        rw [Matrix.cons_val_zero, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      have h1p : dFull 1 ^ p = 1 := by
        dsimp only [dFull]
        rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.one_rpow]
      rw [h5p, h1p]
      push_cast
      ring
    exact hdet_eq
  have hblk_det : ∀ j : Fin 2,
      (1 + Matrix.hyperbolicPow ((diagBlock C m hn j)⁻¹ * D j) p).det =
        ((1 + (3 : ℝ) ^ q : ℝ) : ℂ) := by
    intro j
    have hCj_eq : diagBlock C m hn j = Matrix.diagonal (fun _ : Fin (m j) ↦ (3 : ℂ)) := by
      fin_cases j
      · ext a b; fin_cases a; fin_cases b; rfl
      · ext a b; fin_cases a; fin_cases b; rfl
    have hDj_eq : D j = 1 := rfl
    let dBlk : Fin (m j) → ℝ := fun _ ↦ (3 : ℝ)⁻¹
    have hdBlk : ∀ a : Fin (m j), 0 < dBlk a := fun _ ↦ by dsimp only [dBlk]; norm_num
    have hX_eq : (diagBlock C m hn j)⁻¹ * D j =
        (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) *
          Matrix.diagonal (fun a : Fin (m j) ↦ (dBlk a : ℂ)) *
          (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ)⁻¹ := by
      rw [hCj_eq, hDj_eq, Matrix.one_mul, inv_one, Matrix.mul_one]
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      by_cases hab : a = b
      · subst hab; simp [dBlk]
      · simp [hab]
    have hX_hyp : ((diagBlock C m hn j)⁻¹ * D j).IsPosSpecDiag :=
      ⟨1, dBlk, by simp, hdBlk, hX_eq⟩
    rw [hX_hyp.hyperbolicPow_eq_conj_diagonal (by simp) hdBlk hX_eq p,
      Matrix.one_mul, inv_one, Matrix.mul_one]
    have h3p : (3 : ℝ)⁻¹ ^ p = (3 : ℝ) ^ q := by
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have hsum : (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) +
        Matrix.diagonal (fun a : Fin (m j) ↦ ((dBlk a ^ p : ℝ) : ℂ)) =
        Matrix.diagonal (fun _ : Fin (m j) ↦ ((1 + (3 : ℝ) ^ q : ℝ) : ℂ)) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, ↓reduceIte, dBlk, h3p]
        push_cast
        rfl
      · simp [hab]
    have hdet_eq : ((1 : Matrix (Fin (m j)) (Fin (m j)) ℂ) +
        Matrix.diagonal (fun a : Fin (m j) ↦ ((dBlk a ^ p : ℝ) : ℂ))).det =
        ((1 + (3 : ℝ) ^ q : ℝ) : ℂ) := by
      rw [hsum, Matrix.det_diagonal]
      have hmj1 : m j = 1 := by fin_cases j <;> rfl
      rw [Finset.prod_const, Finset.card_fin, hmj1, pow_one]
    exact hdet_eq
  have hlhs_det : (∏ j : Fin 2, (1 + Matrix.hyperbolicPow ((diagBlock C m hn j)⁻¹ * D j) p).det) =
      (((1 + (3 : ℝ) ^ q) ^ 2 : ℝ) : ℂ) := by
    rw [Fin.prod_univ_two, hblk_det 0, hblk_det 1]
    push_cast
    ring
  rw [hrhs_det, hlhs_det, Complex.lt_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  let F : ℝ → ℝ := fun x ↦ 2 + 2 * (5 : ℝ) ^ x + x
  let G : ℝ → ℝ := fun x ↦ 1 + 2 * (3 : ℝ) ^ x + (9 : ℝ) ^ x
  have hF0 : F 0 ≤ G 0 := by norm_num [F, G]
  have hF_cont : ContinuousOn F (Set.Icc 0 q) := by fun_prop
  have hG_cont : ContinuousOn G (Set.Icc 0 q) := by fun_prop
  have hpow_deriv : ∀ a : ℝ, 0 < a → ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ x * Real.log a) x := fun a ha x ↦ by
    have hfn : (fun t : ℝ ↦ a ^ t) = fun t : ℝ ↦ Real.exp (Real.log a * t) := by
      ext t; rw [Real.rpow_def_of_pos ha]
    rw [hfn, mul_comm]
    simpa [Real.rpow_def_of_pos ha, mul_comm] using ((hasDerivAt_id x).const_mul (Real.log a)).exp
  have hF_diff : ∀ x ∈ Set.Ico 0 q,
      HasDerivWithinAt F (2 * ((5 : ℝ) ^ x * Real.log 5) + 1) (Set.Ici x) x := by
    intro x _
    have h5 := hpow_deriv 5 (by norm_num) x
    convert ((h5.const_mul 2).const_add 2).add (hasDerivAt_id x) |>.hasDerivWithinAt using 1
    ext t; simp [F]
  have hG_diff : ∀ x ∈ Set.Ico 0 q,
      HasDerivWithinAt G (2 * ((3 : ℝ) ^ x * Real.log 3) + (9 : ℝ) ^ x * Real.log 9)
        (Set.Ici x) x := by
    intro x _
    have h3 := hpow_deriv 3 (by norm_num) x
    have h9 := hpow_deriv 9 (by norm_num) x
    convert ((h3.const_mul 2).const_add 1).add h9 |>.hasDerivWithinAt using 1
  have hbound : ∀ x ∈ Set.Ico 0 q,
      2 * ((5 : ℝ) ^ x * Real.log 5) + 1 <
        2 * ((3 : ℝ) ^ x * Real.log 3) + (9 : ℝ) ^ x * Real.log 9 := by
    intro x hx
    have hx_nonneg : 0 ≤ x := hx.1
    have h9eq : (9 : ℝ) ^ x = (3 : ℝ) ^ (2 * x) := by
      have h93 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h93, ← Real.rpow_mul (by norm_num)]
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      have h93 : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      rw [h93, Real.log_pow]
      norm_num
    have hamgm : 2 * (3 : ℝ) ^ (3 * x / 2) ≤ (3 : ℝ) ^ x + (3 : ℝ) ^ (2 * x) := by
      have hhalf : (3 : ℝ) ^ (3 * x / 2) = (3 : ℝ) ^ (x / 2) * (3 : ℝ) ^ x := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hsq : ((3 : ℝ) ^ (x / 2) - (3 : ℝ) ^ x) ^ 2 ≥ 0 := sq_nonneg _
      have hx2 : (3 : ℝ) ^ (x / 2) * (3 : ℝ) ^ (x / 2) = (3 : ℝ) ^ x := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h2x2 : (3 : ℝ) ^ x * (3 : ℝ) ^ x = (3 : ℝ) ^ (2 * x) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      nlinarith
    have h5_le_amgm : (5 : ℝ) ^ x ≤ (3 : ℝ) ^ (3 * x / 2) := by
      have h332 : (3 : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) = (27 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have h5_le_pow : (5 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (3 / 2)]
      have heq3 : (3 : ℝ) ^ (3 * x / 2) = ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ x := by
        rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [heq3]
      exact Real.rpow_le_rpow (by norm_num) h5_le_pow hx_nonneg
    have hlog_gap : 1 < 2 * (2 * Real.log 3 - Real.log 5) := by
      have hexp1 : Real.exp 1 < 81 / 25 := by linarith [Real.exp_one_lt_d9]
      have hlog1 : 1 < Real.log (81 / 25) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hexp1
      have hlog_eq : Real.log (81 / 25) = 2 * (2 * Real.log 3 - Real.log 5) := by
        rw [show (81 / 25 : ℝ) = (3 : ℝ) ^ 4 / (5 : ℝ) ^ 2 by norm_num,
          Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        ring
      linarith
    have h5_ge_one : (1 : ℝ) ≤ (5 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx_nonneg
    have hgap_x : 1 < 2 * (5 : ℝ) ^ x * (2 * Real.log 3 - Real.log 5) := by nlinarith
    have step1 : 2 * (3 : ℝ) ^ (3 * x / 2) * (2 * Real.log 3) ≤
        ((3 : ℝ) ^ x + (3 : ℝ) ^ (2 * x)) * (2 * Real.log 3) :=
      mul_le_mul_of_nonneg_right hamgm (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
    have step2 : 2 * (5 : ℝ) ^ x * (2 * Real.log 3) ≤
        2 * (3 : ℝ) ^ (3 * x / 2) * (2 * Real.log 3) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
    have hderiv_eq : 2 * ((3 : ℝ) ^ x * Real.log 3) + (9 : ℝ) ^ x * Real.log 9 =
        ((3 : ℝ) ^ x + (3 : ℝ) ^ (2 * x)) * (2 * Real.log 3) := by
      rw [h9eq, hlog9]; ring
    linarith
  have hFG := image_le_of_deriv_right_lt_deriv_boundary' hF_cont hF_diff hF0 hG_cont hG_diff
    (fun x hx _ ↦ hbound x hx) ⟨hq.le, le_rfl⟩
  have h9q : (9 : ℝ) ^ q = ((3 : ℝ) ^ q) ^ 2 := by
    have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h9, ← Real.rpow_mul (by norm_num), mul_comm 2 q, Real.rpow_mul (by norm_num)]
    norm_num
  have hGq : G q = (1 + (3 : ℝ) ^ q) ^ 2 := by dsimp only [G]; rw [h9q]; ring
  have hFq : F q = 2 + 2 * (5 : ℝ) ^ q + q := rfl
  linarith

/-- **Example 2.9 (`arXiv:1611.05108v1`)**:
Matic's determinantal inequality (`p = 1`) fails if `D ∈ ℙ_n` is not block-diagonal:
for `C = !![12, 7; 7, 10]` and `D = !![16, 7; 7, 5]`,
`det(I_2 + C⁻¹ D) = 224/71 < 7/2 = det(1 + C_1⁻¹ D_1) det(1 + C_2⁻¹ D_2)`. -/
theorem example_2_9_nonblock_det_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 2)
      (C D : Matrix (Fin 2) (Fin 2) ℂ) (_hC : C.PosDef) (_hD : D.PosDef),
      (1 + C⁻¹ * D).det <
        ∏ j : Fin 2, (1 + (diagBlock C m hn j)⁻¹ * diagBlock D m hn j).det := by
  let m : Fin 2 → ℕ := ![1, 1]
  have hn : ∑ j : Fin 2, m j = 2 := by simp [Fin.sum_univ_two, m]
  let CRat : Matrix (Fin 2) (Fin 2) ℚ := !![12, 7; 7, 10]
  let DRat : Matrix (Fin 2) (Fin 2) ℚ := !![16, 7; 7, 5]
  let C : Matrix (Fin 2) (Fin 2) ℂ := liftRat2 CRat
  let D : Matrix (Fin 2) (Fin 2) ℂ := liftRat2 DRat
  have hC : C.PosDef := by
    refine posDef_liftRat2 (L := !![1, 0; 7 / 12, 1]) (d := ![12, 71 / 12])
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num) ?_
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [CRat, Fin.sum_univ_two]
  have hD : D.PosDef := by
    refine posDef_liftRat2 (L := !![1, 0; 7 / 16, 1]) (d := ![16, 31 / 16])
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i ↦ by fin_cases i <;> norm_num) ?_
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [DRat, Fin.sum_univ_two]
  refine ⟨m, hn, C, D, hC, hD, ?_⟩
  have hC_det : IsUnit C.det := isUnit_det_of_posDef hC
  have hfact : 1 + C⁻¹ * D = C⁻¹ * (C + D) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul C hC_det]
  have hrhs_val : (1 + C⁻¹ * D).det = ((224 / 71 : ℚ) : ℂ) := by
    rw [hfact, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have hC_d : C.det = ((71 : ℚ) : ℂ) := by
      dsimp only [C]; rw [det_liftRat2]; norm_num [Matrix.det_fin_two, CRat]
    have hCD_d : (C + D).det = ((224 : ℚ) : ℂ) := by
      dsimp only [C, D]; rw [← liftRat2_add, det_liftRat2]
      norm_num [Matrix.det_fin_two, CRat, DRat]
    rw [hC_d, hCD_d]
    norm_num
  have hlhs_val : (∏ j : Fin 2, (1 + (diagBlock C m hn j)⁻¹ * diagBlock D m hn j).det) =
      ((7 / 2 : ℚ) : ℂ) := by
    rw [Fin.prod_univ_two]
    have h0 : (1 + (diagBlock C m hn 0)⁻¹ * diagBlock D m hn 0).det = ((7 / 3 : ℚ) : ℂ) := by
      have hm0 : m 0 = 1 := rfl
      have hC0 : diagBlock C m hn 0 =
          (liftRat1 !![12]).submatrix (finCongr hm0) (finCongr hm0) := by
        ext a b; fin_cases a; fin_cases b; rfl
      have hD0 : diagBlock D m hn 0 =
          (liftRat1 !![16]).submatrix (finCongr hm0) (finCongr hm0) := by
        ext a b; fin_cases a; fin_cases b; rfl
      have hinv : (liftRat1 !![12])⁻¹ = liftRat1 !![1 / 12] := by
        refine Matrix.inv_eq_right_inv ?_
        ext a b
        fin_cases a; fin_cases b
        simp [liftRat1, Matrix.mul_apply]
      have hsub : 1 + (diagBlock C m hn 0)⁻¹ * diagBlock D m hn 0 =
          (liftRat1 !![7 / 3]).submatrix (finCongr hm0) (finCongr hm0) := by
        rw [hC0, hD0, submatrix_equiv_inv, hinv, ← submatrix_equiv_mul,
          ← Matrix.submatrix_one_equiv (finCongr hm0)]
        ext a b
        fin_cases a; fin_cases b
        simp [liftRat1, Matrix.mul_apply]
        norm_num
      rw [hsub, Matrix.det_submatrix_equiv_self (finCongr hm0), det_liftRat1]
      norm_num
    have h1 : (1 + (diagBlock C m hn 1)⁻¹ * diagBlock D m hn 1).det = ((3 / 2 : ℚ) : ℂ) := by
      have hm1 : m 1 = 1 := rfl
      have hC1 : diagBlock C m hn 1 =
          (liftRat1 !![10]).submatrix (finCongr hm1) (finCongr hm1) := by
        ext a b; fin_cases a; fin_cases b; rfl
      have hD1 : diagBlock D m hn 1 =
          (liftRat1 !![5]).submatrix (finCongr hm1) (finCongr hm1) := by
        ext a b; fin_cases a; fin_cases b; rfl
      have hinv : (liftRat1 !![10])⁻¹ = liftRat1 !![1 / 10] := by
        refine Matrix.inv_eq_right_inv ?_
        ext a b
        fin_cases a; fin_cases b
        simp [liftRat1, Matrix.mul_apply]
      have hsub : 1 + (diagBlock C m hn 1)⁻¹ * diagBlock D m hn 1 =
          (liftRat1 !![3 / 2]).submatrix (finCongr hm1) (finCongr hm1) := by
        rw [hC1, hD1, submatrix_equiv_inv, hinv, ← submatrix_equiv_mul,
          ← Matrix.submatrix_one_equiv (finCongr hm1)]
        ext a b
        fin_cases a; fin_cases b
        simp [liftRat1, Matrix.mul_apply]
        norm_num
      rw [hsub, Matrix.det_submatrix_equiv_self (finCongr hm1), det_liftRat1]
      norm_num
    rw [h0, h1]
    norm_num
  rw [hrhs_val, hlhs_val, Complex.lt_def]
  simp only [Complex.ratCast_re, Complex.ratCast_im, and_true]
  norm_num

end Examples28And29

section Example210AndRemark211

private def ex210CRat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![65 / 4, 21, 10, 25 / 2;
     21, 159 / 4, 83 / 4, 57 / 2;
     10, 83 / 4, 45 / 2, 111 / 4;
     25 / 2, 57 / 2, 111 / 4, 157 / 4]

private def ex210C0Rat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![65 / 4, 21; 21, 159 / 4]

private def ex210C1Rat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![45 / 2, 111 / 4; 111 / 4, 157 / 4]

private def ex210D0Rat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![147 / 10, 15; 15, 79 / 5]

private def ex210D1Rat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 / 4, 2 / 5; 2 / 5, 4 / 5]

private def ex210DRat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![147 / 10, 15, 0, 0;
     15, 79 / 5, 0, 0;
     0, 0, 1 / 4, 2 / 5;
     0, 0, 2 / 5, 4 / 5]

private lemma ex210C_posDef : (liftRat4 ex210CRat).PosDef :=
  posDef_liftRat4_of_table
    (L := !![1, 0, 0, 0;
             84 / 65, 1, 0, 0;
             8 / 13, 2035 / 3279, 1, 0;
             10 / 13, 1070 / 1093, 162579 / 150685, 1])
    (d := ![65 / 4, 3279 / 260, 150685 / 13116, 1258033 / 301370])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ex210CRat, Fin.sum_univ_four])

private lemma ex210D0_posDef : (liftRat2 ex210D0Rat).PosDef := by
  refine posDef_liftRat2 (L := !![1, 0; 50 / 49, 1]) (d := ![147 / 10, 121 / 245])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> norm_num) ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex210D0Rat, Fin.sum_univ_two]

private lemma ex210D1_posDef : (liftRat2 ex210D1Rat).PosDef := by
  refine posDef_liftRat2 (L := !![1, 0; 8 / 5, 1]) (d := ![1 / 4, 4 / 25])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> norm_num) ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ex210D1Rat, Fin.sum_univ_two]

private lemma inv_sq_add_inv_sq_eq {m : ℕ} {C D : Matrix (Fin m) (Fin m) ℂ}
    (hC : C.PosDef) (hD : D.PosDef) :
    D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹ = (D⁻¹ * D⁻¹) * (D * D + C * C) * (C⁻¹ * C⁻¹) := by
  have hC_det : IsUnit C.det := isUnit_det_of_posDef hC
  have hD_det : IsUnit D.det := isUnit_det_of_posDef hD
  have hD_inv2 : (D⁻¹ * D⁻¹) * (D * D) = 1 := by
    rw [Matrix.mul_assoc D⁻¹ D⁻¹ (D * D), ← Matrix.mul_assoc D⁻¹ D D,
      Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul, Matrix.nonsing_inv_mul D hD_det]
  have hC_inv2 : (C * C) * (C⁻¹ * C⁻¹) = 1 := by
    rw [Matrix.mul_assoc C C (C⁻¹ * C⁻¹), ← Matrix.mul_assoc C C⁻¹ C⁻¹,
      Matrix.mul_nonsing_inv C hC_det, Matrix.one_mul, Matrix.mul_nonsing_inv C hC_det]
  calc D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹
      = C⁻¹ * C⁻¹ + D⁻¹ * D⁻¹ := add_comm _ _
    _ = ((D⁻¹ * D⁻¹) * (D * D)) * (C⁻¹ * C⁻¹) + (D⁻¹ * D⁻¹) * ((C * C) * (C⁻¹ * C⁻¹)) := by
          rw [hD_inv2, hC_inv2, Matrix.one_mul, Matrix.mul_one]
    _ = (D⁻¹ * D⁻¹) * (D * D + C * C) * (C⁻¹ * C⁻¹) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]

private lemma det_inv_sq_add_inv_sq {m : ℕ} {C D : Matrix (Fin m) (Fin m) ℂ}
    (hC : C.PosDef) (hD : D.PosDef) :
    (D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹).det = (D * D + C * C).det / ((D.det ^ 2) * (C.det ^ 2)) := by
  rw [inv_sq_add_inv_sq_eq hC hD, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  ring

/-- **Example 2.10 (`arXiv:1611.05108v1`, Eq. (2.8))**:
For `C ∈ ℙ_n` and block-diagonal `D = D_1 ⊕ ⋯ ⊕ D_k` with `D_j ∈ ℙ_{m_j}`, the inequality
`det(D_1⁻² + C_1⁻²) ⋯ det(D_k⁻² + C_k⁻²) ≤ det(D⁻² + C⁻²)` is false in general
(`det(D⁻² + C⁻²) ≈ 51.0669 < 54.6523 ≈ det(D_1⁻² + C_1⁻²) det(D_2⁻² + C_2⁻²)`). -/
theorem example_2_10_inv_sq_sum_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 4)
      (C : Matrix (Fin 4) (Fin 4) ℂ) (_hC : C.PosDef)
      (D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ) (_hD : ∀ j : Fin 2, (D j).PosDef),
      let Dfull := directSum m hn D
      (Dfull⁻¹ * Dfull⁻¹ + C⁻¹ * C⁻¹).det <
        ∏ j : Fin 2,
          ((D j)⁻¹ * (D j)⁻¹ + (diagBlock C m hn j)⁻¹ * (diagBlock C m hn j)⁻¹).det := by
  let m : Fin 2 → ℕ := ![2, 2]
  have hn : ∑ j : Fin 2, m j = 4 := by simp [Fin.sum_univ_two, m]
  let C : Matrix (Fin 4) (Fin 4) ℂ := liftRat4 ex210CRat
  have hC : C.PosDef := ex210C_posDef
  have hm0 : m 0 = 2 := rfl
  have hm1 : m 1 = 2 := rfl
  let D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ :=
    fun j ↦ match j with
      | ⟨0, _⟩ => liftRat2 ex210D0Rat
      | ⟨1, _⟩ => liftRat2 ex210D1Rat
  have hD0_eq : D 0 = (liftRat2 ex210D0Rat).submatrix (finCongr hm0) (finCongr hm0) := rfl
  have hD1_eq : D 1 = (liftRat2 ex210D1Rat).submatrix (finCongr hm1) (finCongr hm1) := rfl
  have hD : ∀ j : Fin 2, (D j).PosDef := fun j ↦ by
    fin_cases j
    · exact ex210D0_posDef
    · exact ex210D1_posDef
  have hDfull : (directSum m hn D).PosDef := (directSum_posDef_iff m hn D).mpr hD
  refine ⟨m, hn, C, hC, D, hD, ?_⟩
  dsimp only
  have hC0_eq : diagBlock C m hn 0 =
      (liftRat2 ex210C0Rat).submatrix (finCongr hm0) (finCongr hm0) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hC1_eq : diagBlock C m hn 1 =
      (liftRat2 ex210C1Rat).submatrix (finCongr hm1) (finCongr hm1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hDfull_eq : directSum m hn D = liftRat4 ex210DRat := by
    have hs0 : (blockEquiv m hn).symm 0 = ⟨0, finCongr hm0.symm 0⟩ :=
      (blockEquiv m hn).symm_apply_eq.mpr rfl
    have hs1 : (blockEquiv m hn).symm 1 = ⟨0, finCongr hm0.symm 1⟩ :=
      (blockEquiv m hn).symm_apply_eq.mpr rfl
    have hs2 : (blockEquiv m hn).symm 2 = ⟨1, finCongr hm1.symm 0⟩ :=
      (blockEquiv m hn).symm_apply_eq.mpr rfl
    have hs3 : (blockEquiv m hn).symm 3 = ⟨1, finCongr hm1.symm 1⟩ :=
      (blockEquiv m hn).symm_apply_eq.mpr rfl
    have hD0_apply : ∀ a b : Fin (m 0),
        D 0 a b = ((ex210D0Rat (finCongr hm0 a) (finCongr hm0 b) : ℚ) : ℂ) := fun _ _ ↦ rfl
    have hD1_apply : ∀ a b : Fin (m 1),
        D 1 a b = ((ex210D1Rat (finCongr hm1 a) (finCongr hm1 b) : ℚ) : ℂ) := fun _ _ ↦ rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [directSum_def, hs0, hs1, hs2, hs3, hD0_apply, hD1_apply, ex210D0Rat, ex210D1Rat,
        ex210DRat, liftRat4, Matrix.blockDiagonal'_apply]
  have hrhs : ((directSum m hn D)⁻¹ * (directSum m hn D)⁻¹ + C⁻¹ * C⁻¹).det =
      (((10649682077884023871 : ℚ) / 208543816376028441 : ℚ) : ℂ) := by
    rw [det_inv_sq_add_inv_sq hC hDfull]
    have h1 : (directSum m hn D * directSum m hn D + C * C).det =
        (((10649682077884023871 : ℚ) / 25600000000 : ℚ) : ℂ) := by
      rw [hDfull_eq]
      dsimp only [C]
      rw [← liftRat4_mul, ← liftRat4_mul, ← liftRat4_add, det_liftRat4, det_fin_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num [ex210CRat, ex210DRat]
    have h2 : (directSum m hn D).det = ((363 / 1250 : ℚ) : ℂ) := by
      rw [hDfull_eq, det_liftRat4, det_fin_four]
      norm_num [ex210DRat]
    have h3 : C.det = ((1258033 / 128 : ℚ) : ℂ) := by
      dsimp only [C]; rw [det_liftRat4, det_fin_four]
      norm_num [ex210CRat]
    rw [h1, h2, h3]
    norm_num
  have hlhs : (∏ j : Fin 2,
      ((D j)⁻¹ * (D j)⁻¹ + (diagBlock C m hn j)⁻¹ * (diagBlock C m hn j)⁻¹).det) =
      (((28153939817539092476 : ℚ) / 515146445668694961 : ℚ) : ℂ) := by
    rw [Fin.prod_univ_two,
      det_inv_sq_add_inv_sq (diagBlock_posDef hC m hn 0) (hD 0),
      det_inv_sq_add_inv_sq (diagBlock_posDef hC m hn 1) (hD 1)]
    have hC0_d : (diagBlock C m hn 0).det = ((3279 / 16 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm0 hC0_eq]
      norm_num [Matrix.det_fin_two, ex210C0Rat]
    have hD0_d : (D 0).det = ((363 / 50 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm0 hD0_eq]
      norm_num [Matrix.det_fin_two, ex210D0Rat]
    have hS0_d : (D 0 * D 0 + diagBlock C m hn 0 * diagBlock C m hn 0).det =
        (((30741345541 : ℚ) / 160000 : ℚ) : ℂ) := by
      have hsub : D 0 * D 0 + diagBlock C m hn 0 * diagBlock C m hn 0 =
          (liftRat2 (ex210D0Rat * ex210D0Rat + ex210C0Rat * ex210C0Rat)).submatrix
            (finCongr hm0) (finCongr hm0) := by
        rw [hD0_eq, hC0_eq, ← submatrix_equiv_mul, ← submatrix_equiv_mul,
          ← liftRat2_mul, ← liftRat2_mul]
        ext i j; simp [liftRat2]
      rw [det_submatrix_finCongr2 hm0 hsub, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [ex210D0Rat, ex210C0Rat]
    have hD1_d : (D 1).det = ((1 / 25 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm1 hD1_eq]
      norm_num [Matrix.det_fin_two, ex210D1Rat]
    have hC1_d : (diagBlock C m hn 1).det = ((1809 / 16 : ℚ) : ℂ) := by
      rw [det_submatrix_finCongr2 hm1 hC1_eq]
      norm_num [Matrix.det_fin_two, ex210C1Rat]
    have hS1_d : (D 1 * D 1 + diagBlock C m hn 1 * diagBlock C m hn 1).det =
        (((2060624331 : ℚ) / 160000 : ℚ) : ℂ) := by
      have hsub : D 1 * D 1 + diagBlock C m hn 1 * diagBlock C m hn 1 =
          (liftRat2 (ex210D1Rat * ex210D1Rat + ex210C1Rat * ex210C1Rat)).submatrix
            (finCongr hm1) (finCongr hm1) := by
        rw [hD1_eq, hC1_eq, ← submatrix_equiv_mul, ← submatrix_equiv_mul,
          ← liftRat2_mul, ← liftRat2_mul]
        ext i j; simp [liftRat2]
      rw [det_submatrix_finCongr2 hm1 hsub, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [ex210D1Rat, ex210C1Rat]
    rw [hD0_d, hC0_d, hS0_d, hD1_d, hC1_d, hS1_d]
    norm_num
  rw [hrhs, hlhs, Complex.lt_def]
  simp only [Complex.ratCast_re, Complex.ratCast_im, and_true]
  norm_num

private lemma det_one_add_matrixAbs_sq {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosDef) (hD : D.PosDef) :
    (1 + Matrix.hyperbolicPow (matrixAbs (C⁻¹ * D)) 2).det =
      (D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹).det * D.det ^ 2 := by
  have hC_det : IsUnit C.det := isUnit_det_of_posDef hC
  have hD_det : IsUnit D.det := isUnit_det_of_posDef hD
  have hCD_det : IsUnit (C⁻¹ * D).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hC_det.inv.mul hD_det
  rw [hyperbolicPow_matrixAbs_two hCD_det, conjTranspose_mul, hD.isHermitian.eq,
    hC.inv.isHermitian.eq]
  have hfact : 1 + D * (C⁻¹ * C⁻¹) * D = D * (D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹) * D := by
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : D * (D⁻¹ * D⁻¹) * D = 1 := by
      calc D * (D⁻¹ * D⁻¹) * D
          = (D * D⁻¹) * (D⁻¹ * D) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv D hD_det, Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one]
    rw [h1]
  have hassoc : 1 + D * C⁻¹ * (C⁻¹ * D) = 1 + D * (C⁻¹ * C⁻¹) * D := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hfact, Matrix.det_mul, Matrix.det_mul]
  ring

private lemma det_one_add_rpow_neg_mul_rpow {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosDef) (hD : D.PosDef) :
    (1 + Matrix.hyperbolicPow C (-2) * Matrix.hyperbolicPow D 2).det =
      (D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹).det * D.det ^ 2 := by
  have hC_det : IsUnit C.det := isUnit_det_of_posDef hC
  have hD_det : IsUnit D.det := isUnit_det_of_posDef hD
  have hCm2 : Matrix.hyperbolicPow C (-2) = C⁻¹ * C⁻¹ := by
    have h2 : (-2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [h2, hC.isPosSpecDiag.hyperbolicPow_intCast, show (-2 : ℤ) = -(2 : ℕ) by norm_num,
      Matrix.zpow_neg hC_det, zpow_natCast, sq, Matrix.mul_inv_rev]
  have hDp2 : Matrix.hyperbolicPow D 2 = D * D := by
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, hD.isPosSpecDiag.hyperbolicPow_natCast, sq]
  rw [hCm2, hDp2]
  have hfact : 1 + (C⁻¹ * C⁻¹) * (D * D) = (D⁻¹ * D⁻¹ + C⁻¹ * C⁻¹) * (D * D) := by
    rw [Matrix.add_mul]
    have h1 : (D⁻¹ * D⁻¹) * (D * D) = 1 := by
      rw [Matrix.mul_assoc D⁻¹ D⁻¹ (D * D), ← Matrix.mul_assoc D⁻¹ D D,
        Matrix.nonsing_inv_mul D hD_det, Matrix.one_mul, Matrix.nonsing_inv_mul D hD_det]
    rw [h1]
  rw [hfact, Matrix.det_mul, Matrix.det_mul]
  ring

/-- **Example 2.10 — First False Generalization (`arXiv:1611.05108v1`, Eq. (1.4))**:
Replacing `(C⁻¹ D)^p` with `|C⁻¹ D|^p` in Theorem 2.6 fails (for `p = 2`). -/
theorem example_2_10_matrixAbs_sq_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 4)
      (C : Matrix (Fin 4) (Fin 4) ℂ) (_hC : C.PosDef)
      (D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ) (_hD : ∀ j : Fin 2, (D j).PosDef),
      (1 + Matrix.hyperbolicPow (matrixAbs (C⁻¹ * directSum m hn D)) 2).det <
        ∏ j : Fin 2,
          (1 + Matrix.hyperbolicPow (matrixAbs ((diagBlock C m hn j)⁻¹ * D j)) 2).det := by
  obtain ⟨m, hn, C, hC, D, hD, hlt⟩ := example_2_10_inv_sq_sum_false
  have hDfull : (directSum m hn D).PosDef := (directSum_posDef_iff m hn D).mpr hD
  refine ⟨m, hn, C, hC, D, hD, ?_⟩
  rw [det_one_add_matrixAbs_sq hC hDfull]
  have hprod_eq :
      (∏ j : Fin 2,
        (1 + Matrix.hyperbolicPow (matrixAbs ((diagBlock C m hn j)⁻¹ * D j)) 2).det) =
        (∏ j : Fin 2, ((D j)⁻¹ * (D j)⁻¹ + (diagBlock C m hn j)⁻¹ * (diagBlock C m hn j)⁻¹).det) *
          (directSum m hn D).det ^ 2 := by
    simp_rw [det_one_add_matrixAbs_sq (diagBlock_posDef hC m hn _) (hD _), Finset.prod_mul_distrib,
      det_directSum m hn, ← Finset.prod_pow]
  rw [hprod_eq]
  have hdet_pos : 0 < (directSum m hn D).det ^ 2 := by
    rw [det_directSum, Fin.prod_univ_two]
    have h0 := Complex.pos_iff.mp (hD 0).det_pos
    have h1 := Complex.pos_iff.mp (hD 1).det_pos
    have him0 : (D 0).det = (((D 0).det.re : ℝ) : ℂ) := Complex.ext rfl h0.2.symm
    have him1 : (D 1).det = (((D 1).det.re : ℝ) : ℂ) := Complex.ext rfl h1.2.symm
    have hpos : 0 < ((D 0).det.re * (D 1).det.re) ^ 2 :=
      pow_pos (mul_pos h0.1 h1.1) 2
    have heq : ((D 0).det * (D 1).det) ^ 2 =
        ((((D 0).det.re * (D 1).det.re) ^ 2 : ℝ) : ℂ) := by
      calc ((D 0).det * (D 1).det) ^ 2
          = ((((D 0).det.re : ℝ) : ℂ) * (((D 1).det.re : ℝ) : ℂ)) ^ 2 := by
              rw [← him0, ← him1]
        _ = ((((D 0).det.re * (D 1).det.re) ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
    rw [heq, Complex.pos_iff]
    exact ⟨hpos, rfl⟩
  exact mul_lt_mul_of_pos_right hlt hdet_pos

/-- **Example 2.10 — Second False Generalization (`arXiv:1611.05108v1`, Eq. (1.5))**:
Replacing `(C⁻¹ D)^p` with `C^(-p) D^p` in Theorem 2.6 fails (for `p = 2`). -/
theorem example_2_10_symm_rpow_sq_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 4)
      (C : Matrix (Fin 4) (Fin 4) ℂ) (_hC : C.PosDef)
      (D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ) (_hD : ∀ j : Fin 2, (D j).PosDef),
      (1 + Matrix.hyperbolicPow C (-2) * Matrix.hyperbolicPow (directSum m hn D) 2).det <
        ∏ j : Fin 2,
          (1 + Matrix.hyperbolicPow (diagBlock C m hn j) (-2) *
            Matrix.hyperbolicPow (D j) 2).det := by
  obtain ⟨m, hn, C, hC, D, hD, hlt⟩ := example_2_10_inv_sq_sum_false
  have hDfull : (directSum m hn D).PosDef := (directSum_posDef_iff m hn D).mpr hD
  refine ⟨m, hn, C, hC, D, hD, ?_⟩
  rw [det_one_add_rpow_neg_mul_rpow hC hDfull]
  have hprod_eq :
      (∏ j : Fin 2,
        (1 + Matrix.hyperbolicPow (diagBlock C m hn j) (-2) *
          Matrix.hyperbolicPow (D j) 2).det) =
        (∏ j : Fin 2, ((D j)⁻¹ * (D j)⁻¹ + (diagBlock C m hn j)⁻¹ * (diagBlock C m hn j)⁻¹).det) *
          (directSum m hn D).det ^ 2 := by
    simp_rw [det_one_add_rpow_neg_mul_rpow (diagBlock_posDef hC m hn _) (hD _),
      Finset.prod_mul_distrib, det_directSum m hn, ← Finset.prod_pow]
  rw [hprod_eq]
  have hdet_pos : 0 < (directSum m hn D).det ^ 2 := by
    rw [det_directSum, Fin.prod_univ_two]
    have h0 := Complex.pos_iff.mp (hD 0).det_pos
    have h1 := Complex.pos_iff.mp (hD 1).det_pos
    have him0 : (D 0).det = (((D 0).det.re : ℝ) : ℂ) := Complex.ext rfl h0.2.symm
    have him1 : (D 1).det = (((D 1).det.re : ℝ) : ℂ) := Complex.ext rfl h1.2.symm
    have hpos : 0 < ((D 0).det.re * (D 1).det.re) ^ 2 :=
      pow_pos (mul_pos h0.1 h1.1) 2
    have heq : ((D 0).det * (D 1).det) ^ 2 =
        ((((D 0).det.re * (D 1).det.re) ^ 2 : ℝ) : ℂ) := by
      calc ((D 0).det * (D 1).det) ^ 2
          = ((((D 0).det.re : ℝ) : ℂ) * (((D 1).det.re : ℝ) : ℂ)) ^ 2 := by
              rw [← him0, ← him1]
        _ = ((((D 0).det.re * (D 1).det.re) ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
    rw [heq, Complex.pos_iff]
    exact ⟨hpos, rfl⟩
  exact mul_lt_mul_of_pos_right hlt hdet_pos

/-- **Remark 2.11 (`arXiv:1611.05108v1`)**:
Replacing eigenvalues `λ(·)` with singular values `s(·)` in Theorem 2.1 fails:
`s(C_1⁻¹ D_1 ⊕ C_2⁻¹ D_2) ⊀_{w log} s(C⁻¹ D)`. -/
theorem remark_2_11_singularValues_weaklyLogSubmajorizedBy_false :
    ∃ (m : Fin 2 → ℕ) (hn : ∑ j : Fin 2, m j = 4)
      (C : Matrix (Fin 4) (Fin 4) ℂ) (_hC : C.PosDef)
      (D : ∀ j : Fin 2, Matrix (Fin (m j)) (Fin (m j)) ℂ) (_hD : ∀ j : Fin 2, (D j).PosDef),
      ¬ Convex.WeaklyLogSubmajorizedBy
        (singularValuesFin (directSum m hn (fun j ↦ (diagBlock C m hn j)⁻¹ * D j)))
        (singularValuesFin (C⁻¹ * directSum m hn D)) := by
  obtain ⟨m, hn, C, hC, D, hD, hlt⟩ := example_2_10_matrixAbs_sq_false
  refine ⟨m, hn, C, hC, D, hD, fun hlog ↦ ?_⟩
  have hle := prod_det_one_add_sq_le_of_singularValues_weaklyLogSubmajorizedBy m hn
    (fun j ↦ (diagBlock C m hn j)⁻¹ * D j) (C⁻¹ * directSum m hn D) hlog
  have hDfull : (directSum m hn D).PosDef := (directSum_posDef_iff m hn D).mpr hD
  have hC_det : IsUnit C.det := isUnit_det_of_posDef hC
  have hDfull_det : IsUnit (directSum m hn D).det := isUnit_det_of_posDef hDfull
  have hfull_det : IsUnit (C⁻¹ * directSum m hn D).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact hC_det.inv.mul hDfull_det
  have hblk_det : ∀ j : Fin 2, IsUnit ((diagBlock C m hn j)⁻¹ * D j).det := fun j ↦ by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact (isUnit_det_of_posDef (diagBlock_posDef hC m hn j)).inv.mul
      (isUnit_det_of_posDef (hD j))
  rw [← hyperbolicPow_matrixAbs_two hfull_det] at hle
  have hle' : (∏ j : Fin 2,
      (1 + Matrix.hyperbolicPow (matrixAbs ((diagBlock C m hn j)⁻¹ * D j)) 2).det) ≤
      (1 + Matrix.hyperbolicPow (matrixAbs (C⁻¹ * directSum m hn D)) 2).det := by
    simpa only [hyperbolicPow_matrixAbs_two (hblk_det _)] using hle
  exact (not_le_of_gt hlt) hle'

end Example210AndRemark211

end Papers.arxiv_1611_05108
