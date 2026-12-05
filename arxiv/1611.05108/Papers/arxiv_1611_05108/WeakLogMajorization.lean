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

public import Papers.arxiv_1611_05108.Hyperbolic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Weak Log-Majorization and Generalizations of Matic's Determinantal Inequality

This module formalizes the positive theorems and remarks of Section 1 and Section 2 of
`arXiv:1611.05108v1` (*"Weak log majorization and determinantal inequalities"* by Tin-Yau Tam
and Pingping Zhang):

1. **Theorem 2.1 (Eqs. (1.2), (2.1), `eigenvalues₀_directSum_inv_mul_weaklyLogSubmajorizedBy`)**:
   for positive definite `C ∈ ℙ_n` partitioned along `(m, hn)` with main diagonal blocks
   `C_j = diagBlock C m hn j` and positive definite `D_j ∈ ℙ_{m_j}`, setting `D = directSum m hn D`,
   `λ(C_0⁻¹ D_0 ⊕ ⋯ ⊕ C_{k-1}⁻¹ D_{k-1}) ≺_{w log} λ(C⁻¹ D)`.
2. **Remark 2.4 (Eq. (2.5), `prod_tail_eigenvalues_le`, `det_le_prod_det_diagBlock`)**:
   specializing `D = I_n` yields `∏_{i ≥ r} λ_i(C) ≤ ∏_{i ≥ r} λ_i(C_0 ⊕ ⋯ ⊕ C_{k-1})` and
   Fischer's inequality `det C ≤ ∏_j det C_j`.
3. **Remark 2.5 (`eigenvalues₀_diagBlock_inv_mul_le`,
   `zeroPad_eigenvalues₀_diagBlock_inv_mul_le`)**:
   Wang–Xi–Zhang block dominance `λ_r(C_j⁻¹ D_j) ≤ λ_r(C⁻¹ D)` for `C > 0` and `D ≥ 0`.
4. **Theorem 2.6 (Eq. (1.3) / Eq. (2.6), `prod_det_one_add_hyperbolicPow_le`)** and
   **Theorem 1.1 / Remark 2.7 (Eq. (1.1), `prod_det_one_add_inv_mul_le`)**:
   for every `p ≥ 0`, `∏_j det(I_{m_j} + (C_j⁻¹ D_j)^p) ≤ det(I_n + (C⁻¹ D)^p)`, reducing at
   `p = 1` to Matic's inequality `∏_j det(I_{m_j} + C_j⁻¹ D_j) ≤ det(I_n + C⁻¹ D)`.

## Main declarations

* `Papers.arxiv_1611_05108.eigenvalues₀_directSum_inv_mul_weaklyLogSubmajorizedBy`
* `Papers.arxiv_1611_05108.prod_det_one_add_hyperbolicPow_le`,
  `Papers.arxiv_1611_05108.prod_det_one_add_inv_mul_le`
* `Papers.arxiv_1611_05108.prod_tail_eigenvalues_le`,
  `Papers.arxiv_1611_05108.det_le_prod_det_diagBlock`
* `Papers.arxiv_1611_05108.zeroPadEigenvalues`,
  `Papers.arxiv_1611_05108.eigenvalues₀_diagBlock_inv_mul_le`,
  `Papers.arxiv_1611_05108.zeroPad_eigenvalues₀_diagBlock_inv_mul_le`

## Source correspondence

* `arXiv:1611.05108v1`, Section 1 (Theorem 1.1, Eqs. (1.1)–(1.3))
  and Section 2 (Theorem 2.1, Remarks 2.4–2.5, Theorem 2.6, Remark 2.7).
-/

public section

noncomputable section

open Finset Matrix NormedSpace Unitary
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_1611_05108

/-! ### 1. Cardinality & Partition Transfer Helpers -/

section TransferHelpers

theorem prefixProd_comp_finCongr {N₁ N₂ : ℕ} (h : N₁ = N₂) (u : Fin N₁ → ℝ) (r : ℕ) :
    Convex.prefixProd r (u ∘ finCongr h.symm) = Convex.prefixProd r u := by
  rw [Convex.prefixProd_def, Convex.prefixProd_def]
  have hbij : (univ.filter fun i : Fin N₂ ↦ i.val < r) =
      (univ.filter fun j : Fin N₁ ↦ j.val < r).map (finCongr h).toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    refine ⟨fun hi ↦ ⟨finCongr h.symm i, by simpa using hi, by simp⟩, fun ⟨j, hj, hij⟩ ↦ ?_⟩
    rw [← hij]
    simpa using hj
  rw [hbij, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

theorem prefixSum_comp_finCongr {N₁ N₂ : ℕ} (h : N₁ = N₂) (u : Fin N₁ → ℝ) (r : ℕ) :
    TauCeti.prefixSum r (u ∘ finCongr h.symm) = TauCeti.prefixSum r u := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  have hbij : (univ.filter fun i : Fin N₂ ↦ i.val < r) =
      (univ.filter fun j : Fin N₁ ↦ j.val < r).map (finCongr h).toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    refine ⟨fun hi ↦ ⟨finCongr h.symm i, by simpa using hi, by simp⟩, fun ⟨j, hj, hij⟩ ↦ ?_⟩
    rw [← hij]
    simpa using hj
  rw [hbij, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

theorem weaklyLogSubmajorizedBy_finCongr {N₁ N₂ : ℕ} (h : N₁ = N₂)
    {x y : Fin N₁ → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hlog : Convex.WeaklyLogSubmajorizedBy x y) :
    Convex.WeaklyLogSubmajorizedBy (x ∘ finCongr h.symm) (y ∘ finCongr h.symm) := by
  have hx' : Antitone (x ∘ finCongr h.symm) := fun _ _ hij ↦ hx hij
  have hy' : Antitone (y ∘ finCongr h.symm) := fun _ _ hij ↦ hy hij
  rw [Convex.weaklyLogSubmajorizedBy_def] at hlog ⊢
  refine ⟨fun i ↦ hlog.1 (finCongr h.symm i), fun i ↦ hlog.2.1 (finCongr h.symm i), fun r ↦ ?_⟩
  rw [TauCeti.decSort_eq_self_of_antitone hx', TauCeti.decSort_eq_self_of_antitone hy',
    prefixProd_comp_finCongr h x r, prefixProd_comp_finCongr h y r]
  have hr := hlog.2.2 r
  rwa [TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy] at hr

theorem weaklySubmajorizedBy_finCongr {N₁ N₂ : ℕ} (h : N₁ = N₂)
    {x y : Fin N₁ → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hsub : TauCeti.WeaklySubmajorizedBy x y) :
    TauCeti.WeaklySubmajorizedBy (x ∘ finCongr h.symm) (y ∘ finCongr h.symm) := by
  have hx' : Antitone (x ∘ finCongr h.symm) := fun _ _ hij ↦ hx hij
  have hy' : Antitone (y ∘ finCongr h.symm) := fun _ _ hij ↦ hy hij
  rw [TauCeti.weaklySubmajorizedBy_def] at hsub ⊢
  intro r
  rw [TauCeti.decSort_eq_self_of_antitone hx', TauCeti.decSort_eq_self_of_antitone hy',
    prefixSum_comp_finCongr h x r, prefixSum_comp_finCongr h y r]
  have hr := hsub r
  rwa [TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy] at hr

theorem directSum_inv_mul_isPosSpecDiag {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    {D : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hD : ∀ j : Fin k, (D j).PosDef) :
    (directSum m hn (fun j ↦ (diagBlock C m hn j)⁻¹ * D j)).IsPosSpecDiag :=
  isPosSpecDiag_directSum m hn fun j ↦
    posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn j) (hD j)

theorem inv_mul_directSum_isPosSpecDiag {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    {D : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hD : ∀ j : Fin k, (D j).PosDef) :
    (C⁻¹ * directSum m hn D).IsPosSpecDiag :=
  posDef_inv_mul_isPosSpecDiag hC ((directSum_posDef_iff m hn D).mpr hD)

end TransferHelpers

/-! ### 2. Main Theorems and Remarks (Theorems 2.1, 2.6, 1.1 and Remarks 2.4–2.7) -/

section MainTheorems

/-- **Main Theorem (`arXiv:1611.05108v1`, Theorem 2.1, Eq. (1.2) / Eq. (2.1))**:
Let `C ∈ ℙ_n` be partitioned according to `m : Fin k → ℕ` (`∑ j, m j = n`) with main diagonal
blocks `C_j = diagBlock C m hn j`, and let `D_j ∈ ℙ_{m_j}` with `D = directSum m hn D`. Then
`λ(C_0⁻¹ D_0 ⊕ ⋯ ⊕ C_{k-1}⁻¹ D_{k-1}) ≺_{w log} λ(C⁻¹ D)`. -/
theorem eigenvalues₀_directSum_inv_mul_weaklyLogSubmajorizedBy {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    {D : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hD : ∀ j : Fin k, (D j).PosDef) :
    Convex.WeaklyLogSubmajorizedBy
      (eigFin (directSum_inv_mul_isPosSpecDiag m hn hC hD))
      (eigFin (inv_mul_directSum_isPosSpecDiag m hn hC hD)) := by
  let e : (Σ j : Fin k, Fin (m j)) ≃ Fin n := blockEquiv m hn
  let Cσ : Matrix (Σ j : Fin k, Fin (m j)) (Σ j : Fin k, Fin (m j)) ℂ := C.submatrix e e
  have hCσ : Cσ.PosDef := hC.submatrix e.injective
  have hcardσ : Fintype.card (Σ j : Fin k, Fin (m j)) = Fintype.card (Fin n) := by
    simp [Fintype.card_sigma, hn]
  have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
  let XσBlk : Matrix (Σ j : Fin k, Fin (m j)) (Σ j : Fin k, Fin (m j)) ℂ :=
    Matrix.blockDiagonal' (fun j ↦ (Matrix.sigmaBlock Cσ j j)⁻¹ * D j)
  have hXσBlk : XσBlk.IsPosSpecDiag :=
    Matrix.IsPosSpecDiag.blockDiagonal' fun j ↦ (hCσ.sigmaBlock j).isPosSpecDiag_inv_mul (hD j)
  have hblk_eq : (fun j : Fin k ↦ (diagBlock C m hn j)⁻¹ * D j) =
      (fun j : Fin k ↦ (Matrix.sigmaBlock Cσ j j)⁻¹ * D j) := by
    ext j a b
    have hcb : diagBlock C m hn j = Matrix.sigmaBlock Cσ j j := rfl
    rw [hcb]
  have hXσBlk_sub : directSum m hn (fun j ↦ (diagBlock C m hn j)⁻¹ * D j) =
      XσBlk.submatrix e.symm e.symm := by
    rw [directSum_def, hblk_eq]
  have hL_hyp : (XσBlk.submatrix e.symm e.symm).IsPosSpecDiag :=
    hXσBlk_sub ▸ directSum_inv_mul_isPosSpecDiag m hn hC hD
  have hL_eig : (directSum_inv_mul_isPosSpecDiag m hn hC hD).eigenvalues₀ =
      hXσBlk.eigenvalues₀ ∘ finCongr hcardσ.symm := by
    have h0 := eigenvalues₀_submatrix_equiv e.symm hcardσ hXσBlk hL_hyp
    have h1 : (directSum_inv_mul_isPosSpecDiag m hn hC hD).eigenvalues₀ = hL_hyp.eigenvalues₀ := by
      congr 1
    exact h1.trans h0
  let XσFull : Matrix (Σ j : Fin k, Fin (m j)) (Σ j : Fin k, Fin (m j)) ℂ :=
    Cσ⁻¹ * Matrix.blockDiagonal' D
  have hXσFull : XσFull.IsPosSpecDiag :=
    hCσ.isPosSpecDiag_inv_mul ((Matrix.posDef_blockDiagonal'_iff_posDef D).mpr hD)
  have hXσFull_sub : C⁻¹ * directSum m hn D = XσFull.submatrix e.symm e.symm := by
    have hCe : C = Cσ.submatrix e.symm e.symm := by
      ext i j; simp [Cσ, e]
    calc C⁻¹ * directSum m hn D
        = (Cσ.submatrix e.symm e.symm)⁻¹ * (Matrix.blockDiagonal' D).submatrix e.symm e.symm := by
            rw [← hCe, directSum_def]
      _ = (Cσ⁻¹).submatrix e.symm e.symm * (Matrix.blockDiagonal' D).submatrix e.symm e.symm := by
            rw [submatrix_equiv_inv]
      _ = (Cσ⁻¹ * Matrix.blockDiagonal' D).submatrix e.symm e.symm :=
            (submatrix_equiv_mul e.symm Cσ⁻¹ (Matrix.blockDiagonal' D)).symm
  have hR_hyp : (XσFull.submatrix e.symm e.symm).IsPosSpecDiag :=
    hXσFull_sub ▸ inv_mul_directSum_isPosSpecDiag m hn hC hD
  have hR_eig : (inv_mul_directSum_isPosSpecDiag m hn hC hD).eigenvalues₀ =
      hXσFull.eigenvalues₀ ∘ finCongr hcardσ.symm := by
    have h0 := eigenvalues₀_submatrix_equiv e.symm hcardσ hXσFull hR_hyp
    have h1 : (inv_mul_directSum_isPosSpecDiag m hn hC hD).eigenvalues₀ = hR_hyp.eigenvalues₀ := by
      congr 1
    exact h1.trans h0
  have hmain := hCσ.eigenvalues₀_diagSigmaBlock_inv_mul_weaklyLogSubmajorizedBy hD
  have hstep1 := weaklyLogSubmajorizedBy_finCongr hcardσ hXσBlk.eigenvalues₀_antitone
    hXσFull.eigenvalues₀_antitone hmain
  rw [← hL_eig, ← hR_eig] at hstep1
  exact weaklyLogSubmajorizedBy_finCongr hcard_fin
    (directSum_inv_mul_isPosSpecDiag m hn hC hD).eigenvalues₀_antitone
    (inv_mul_directSum_isPosSpecDiag m hn hC hD).eigenvalues₀_antitone hstep1

/-- **Generalized Matic Determinantal Inequality (`arXiv:1611.05108v1`, Eq. (1.3) and
Theorem 2.6, Eq. (2.6))**:
For `C ∈ ℙ_n` partitioned along `(m, hn)` with main diagonal blocks `C_j = diagBlock C m hn j`,
`D_j ∈ ℙ_{m_j}`, `D = directSum m hn D`, and every real `p ≥ 0`,
`∏ j, det(I_{m_j} + (C_j⁻¹ D_j)^p) ≤ det(I_n + (C⁻¹ D)^p)`. -/
theorem prod_det_one_add_hyperbolicPow_le {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    {D : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hD : ∀ j : Fin k, (D j).PosDef)
    {p : ℝ} (hp : 0 ≤ p) :
    ∏ j : Fin k, (1 + Matrix.hyperbolicPow ((diagBlock C m hn j)⁻¹ * D j) p).det ≤
      (1 + Matrix.hyperbolicPow (C⁻¹ * directSum m hn D) p).det := by
  have hlog := eigenvalues₀_directSum_inv_mul_weaklyLogSubmajorizedBy m hn hC hD
  have hreal := hlog.prod_one_add_rpow_le hp
  let Xj : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ := fun j ↦ (diagBlock C m hn j)⁻¹ * D j
  have hXj : ∀ j : Fin k, (Xj j).IsPosSpecDiag :=
    fun j ↦ posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn j) (hD j)
  have hXblk : (directSum m hn Xj).IsPosSpecDiag := directSum_inv_mul_isPosSpecDiag m hn hC hD
  have hXfull : (C⁻¹ * directSum m hn D).IsPosSpecDiag :=
    inv_mul_directSum_isPosSpecDiag m hn hC hD
  have hdet_blk : (1 + Matrix.hyperbolicPow (directSum m hn Xj) p).det =
      ∏ j : Fin k, (1 + Matrix.hyperbolicPow (Xj j) p).det := by
    rw [hyperbolicPow_directSum m hn hXj p, ← directSum_one m hn, ← directSum_add, det_directSum]
  have hlhs : (∏ j : Fin k, (1 + Matrix.hyperbolicPow (Xj j) p).det) =
      ((∏ i : Fin n, (1 + eigFin hXblk i ^ p : ℝ) : ℝ) : ℂ) := by
    rw [← hdet_blk, det_one_add_hyperbolicPow_eq_prod hXblk p]
    push_cast
    rfl
  have hrhs : (1 + Matrix.hyperbolicPow (C⁻¹ * directSum m hn D) p).det =
      ((∏ i : Fin n, (1 + eigFin hXfull i ^ p : ℝ) : ℝ) : ℂ) := by
    rw [det_one_add_hyperbolicPow_eq_prod hXfull p]
    push_cast
    rfl
  rw [hlhs, hrhs, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact hreal

/-- **Matic's Determinantal Inequality (`arXiv:1611.05108v1`, Theorem 1.1 / Remark 2.7,
Eq. (1.1))**:
The `p = 1` specialization of Theorem 2.6:
`∏ j, det(I_{m_j} + C_j⁻¹ D_j) ≤ det(I_n + C⁻¹ D)`. -/
theorem prod_det_one_add_inv_mul_le {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    {D : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hD : ∀ j : Fin k, (D j).PosDef) :
    ∏ j : Fin k, (1 + (diagBlock C m hn j)⁻¹ * D j).det ≤
      (1 + C⁻¹ * directSum m hn D).det := by
  have h1 := prod_det_one_add_hyperbolicPow_le m hn hC hD (p := 1) (by norm_num)
  have hblk_pow : ∀ j : Fin k,
      Matrix.hyperbolicPow ((diagBlock C m hn j)⁻¹ * D j) 1 = (diagBlock C m hn j)⁻¹ * D j :=
    fun j ↦ (posDef_inv_mul_isPosSpecDiag (diagBlock_posDef hC m hn j) (hD j)).hyperbolicPow_one
  have hfull_pow :
      Matrix.hyperbolicPow (C⁻¹ * directSum m hn D) 1 = C⁻¹ * directSum m hn D :=
    (inv_mul_directSum_isPosSpecDiag m hn hC hD).hyperbolicPow_one
  simpa only [hblk_pow, hfull_pow] using h1

/-- **Tail Eigenvalue Product and Fischer Inequality (`arXiv:1611.05108v1`, Remark 2.4,
Eq. (2.5))**:
Taking `D = I_n` in Theorem 2.1 gives:
1. For every `r : ℕ`, `∏_{i ≥ r} λ_i(C) ≤ ∏_{i ≥ r} λ_i(C_0 ⊕ ⋯ ⊕ C_{k-1})`.
2. In particular (`r = 0`), Fischer's inequality `det C ≤ ∏ j, det C_j`. -/
theorem prod_tail_eigenvalues_le {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef) (r : ℕ) :
    (∏ i : Fin n with r ≤ i.val, hermEigFin hC.isHermitian i) ≤
      ∏ i : Fin n with r ≤ i.val,
        hermEigFin ((directSum_posDef_iff m hn (diagBlock C m hn)).mpr
          (fun j ↦ diagBlock_posDef hC m hn j)).isHermitian i := by
  let D : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ := fun _ ↦ 1
  have hD : ∀ j : Fin k, (D j).PosDef := fun _ ↦ Matrix.PosDef.one
  have hlog := eigenvalues₀_directSum_inv_mul_weaklyLogSubmajorizedBy m hn hC hD
  have hBD : (directSum m hn (diagBlock C m hn)).PosDef :=
    (directSum_posDef_iff m hn (diagBlock C m hn)).mpr (fun j ↦ diagBlock_posDef hC m hn j)
  have hBD_inv_eq : directSum m hn (fun j ↦ (diagBlock C m hn j)⁻¹ * D j) =
      (directSum m hn (diagBlock C m hn))⁻¹ := by
    have hmul : (fun j : Fin k ↦ (diagBlock C m hn j)⁻¹ * D j) =
        fun j : Fin k ↦ (diagBlock C m hn j)⁻¹ := by
      ext j a b; simp [D]
    rw [hmul, ← directSum_inv m hn (diagBlock C m hn)
      (fun j ↦ (diagBlock_posDef hC m hn j).isUnit.map Matrix.detMonoidHom)]
  have hC_inv_eq : C⁻¹ * directSum m hn D = C⁻¹ := by
    rw [directSum_one m hn, Matrix.mul_one]
  have hL_eig : eigFin (directSum_inv_mul_isPosSpecDiag m hn hC hD) =
      fun i : Fin n ↦ (hermEigFin hBD.isHermitian (Fin.revPerm i))⁻¹ := by
    have hL_hyp : ((directSum m hn (diagBlock C m hn))⁻¹).IsPosSpecDiag :=
      hBD_inv_eq ▸ directSum_inv_mul_isPosSpecDiag m hn hC hD
    have heq1 : eigFin (directSum_inv_mul_isPosSpecDiag m hn hC hD) = eigFin hL_hyp := by
      congr 1
    have heq2 : eigFin hL_hyp = hermEigFin hBD.inv.isHermitian :=
      (hermEigFin_eq_eigFin hBD.inv).symm
    ext i
    rw [heq1, heq2, hermEigFin_inv hBD i]
  have hR_eig : eigFin (inv_mul_directSum_isPosSpecDiag m hn hC hD) =
      fun i : Fin n ↦ (hermEigFin hC.isHermitian (Fin.revPerm i))⁻¹ := by
    have hR_hyp : (C⁻¹).IsPosSpecDiag := hC_inv_eq ▸ inv_mul_directSum_isPosSpecDiag m hn hC hD
    have heq1 : eigFin (inv_mul_directSum_isPosSpecDiag m hn hC hD) = eigFin hR_hyp := by
      congr 1
    have heq2 : eigFin hR_hyp = hermEigFin hC.inv.isHermitian :=
      (hermEigFin_eq_eigFin hC.inv).symm
    ext i
    rw [heq1, heq2, hermEigFin_inv hC i]
  set r₀ : ℕ := min r n
  have hr_filter : ∀ u : Fin n → ℝ,
      (∏ i : Fin n with r ≤ i.val, u i) = ∏ i : Fin n with r₀ ≤ i.val, u i := fun u ↦ by
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, r₀]
    omega
  rw [hr_filter (hermEigFin hC.isHermitian), hr_filter (hermEigFin hBD.isHermitian)]
  have hBD_pos : ∀ i : Fin n, 0 < hermEigFin hBD.isHermitian i := fun i ↦ by
    rw [hermEigFin_eq_eigFin hBD]; exact eigFin_pos hBD.isPosSpecDiag i
  have hC_pos : ∀ i : Fin n, 0 < hermEigFin hC.isHermitian i := fun i ↦ by
    rw [hermEigFin_eq_eigFin hC]; exact eigFin_pos hC.isPosSpecDiag i
  have hAntiL : Antitone (fun i : Fin n ↦ (hermEigFin hBD.isHermitian (Fin.revPerm i))⁻¹) := by
    intro a b hab
    exact (inv_le_inv₀ (hBD_pos _) (hBD_pos _)).mpr
      (hermEigFin_antitone hBD.isHermitian (Fin.rev_le_rev.mpr hab))
  have hAntiR : Antitone (fun i : Fin n ↦ (hermEigFin hC.isHermitian (Fin.revPerm i))⁻¹) := by
    intro a b hab
    exact (inv_le_inv₀ (hC_pos _) (hC_pos _)).mpr
      (hermEigFin_antitone hC.isHermitian (Fin.rev_le_rev.mpr hab))
  have hk := hlog.prod_le (n - r₀)
  rw [hL_eig, hR_eig, TauCeti.decSort_eq_self_of_antitone hAntiL,
    TauCeti.decSort_eq_self_of_antitone hAntiR, Convex.prefixProd_def,
    Convex.prefixProd_def] at hk
  have hrev_filter : (univ.filter fun i : Fin n ↦ i.val < n - r₀) =
      (univ.filter fun j : Fin n ↦ r₀ ≤ j.val).map (Fin.revPerm).toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply]
    refine ⟨fun hi ↦ ⟨Fin.rev i, ?_, Fin.rev_rev i⟩, fun ⟨j, hj, hij⟩ ↦ ?_⟩
    · rw [Fin.val_rev]; omega
    · rw [← hij, Fin.val_rev]; omega
  rw [hrev_filter, Finset.prod_map, Finset.prod_map] at hk
  simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev, Finset.prod_inv_distrib] at hk
  have hC_filt : (∏ i : Fin n with r₀ ≤ i.val, hermEigFin hC.isHermitian i) =
      ∏ x ∈ univ.filter fun j : Fin n ↦ r₀ ≤ j.val, hermEigFin hC.isHermitian x := rfl
  have hBD_filt : (∏ i : Fin n with r₀ ≤ i.val, hermEigFin hBD.isHermitian i) =
      ∏ x ∈ univ.filter fun j : Fin n ↦ r₀ ≤ j.val, hermEigFin hBD.isHermitian x := rfl
  rw [hC_filt, hBD_filt]
  exact (inv_le_inv₀
    (Finset.prod_pos fun i _ ↦ hBD_pos i)
    (Finset.prod_pos fun i _ ↦ hC_pos i)).mp hk

/-- **Fischer's Inequality (`arXiv:1611.05108v1`, Remark 2.4)**:
For `C ∈ ℙ_n` partitioned into main diagonal blocks `C_j`, `det C ≤ ∏ j, det C_j`. -/
theorem det_le_prod_det_diagBlock {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef) :
    C.det ≤ ∏ j : Fin k, (diagBlock C m hn j).det := by
  have htail := prod_tail_eigenvalues_le m hn hC 0
  have h0_eq : ∀ u : Fin n → ℝ, (∏ i : Fin n with 0 ≤ i.val, u i) = ∏ i : Fin n, u i :=
    fun u ↦ by simp
  rw [h0_eq, h0_eq] at htail
  let hBD : (directSum m hn (diagBlock C m hn)).PosDef :=
    (directSum_posDef_iff m hn (diagBlock C m hn)).mpr (fun j ↦ diagBlock_posDef hC m hn j)
  have hC_det : C.det = ((∏ i : Fin n, hermEigFin hC.isHermitian i : ℝ) : ℂ) := by
    rw [det_eq_prod_hermEigFin hC.isHermitian]
    push_cast
    rfl
  have hBD_det : (∏ j : Fin k, (diagBlock C m hn j).det) =
      ((∏ i : Fin n, hermEigFin hBD.isHermitian i : ℝ) : ℂ) := by
    rw [← det_directSum m hn (diagBlock C m hn), det_eq_prod_hermEigFin hBD.isHermitian]
    push_cast
    rfl
  rw [hC_det, hBD_det, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact htail

/-- **Wang–Xi–Zhang Block Dominance (`arXiv:1611.05108v1`, Remark 2.5)**:
For `C ∈ ℙ_n` and positive semidefinite `D ∈ M_n(ℂ)` (`D ≥ 0`) partitioned along `(m, hn)`,
`C_j⁻¹ D_j` and `C⁻¹ D` have real nonnegative spectrum and
`λ_r(C_j⁻¹ D_j) ≤ λ_r(C⁻¹ D)` for every block `j` and index `r : Fin (m j)`. -/
theorem eigenvalues₀_diagBlock_inv_mul_le {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {C D : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef) (hD : D.PosSemidef)
    (j : Fin k)
    (hj : ((diagBlock C m hn j)⁻¹ * diagBlock D m hn j).IsRealSpecDiag)
    (hfull : (C⁻¹ * D).IsRealSpecDiag)
    (hmj : m j ≤ n) (r : Fin (m j)) :
    realEigFin hj r ≤ realEigFin hfull (Fin.castLE hmj r) := by
  let e : (Σ l : Fin k, Fin (m l)) ≃ Fin n := blockEquiv m hn
  let Cσ : Matrix (Σ l : Fin k, Fin (m l)) (Σ l : Fin k, Fin (m l)) ℂ := C.submatrix e e
  let Dσ : Matrix (Σ l : Fin k, Fin (m l)) (Σ l : Fin k, Fin (m l)) ℂ := D.submatrix e e
  have hCσ : Cσ.PosDef := hC.submatrix e.injective
  have hDσ : Dσ.PosSemidef := hD.submatrix e
  have hC_sub : Matrix.sigmaBlock Cσ j j = diagBlock C m hn j :=
    sigmaBlock_submatrix_blockEquiv C m hn j
  have hD_sub : Matrix.sigmaBlock Dσ j j = diagBlock D m hn j :=
    sigmaBlock_submatrix_blockEquiv D m hn j
  have hjσ : ((Matrix.sigmaBlock Cσ j j)⁻¹ * Matrix.sigmaBlock Dσ j j).IsRealSpecDiag := by
    rwa [hC_sub, hD_sub]
  have hj_eq : hj.eigenvalues₀ = hjσ.eigenvalues₀ := by
    congr 1
  have hfullσ_eq : C⁻¹ * D = (Cσ⁻¹ * Dσ).submatrix e.symm e.symm := by
    have hCe : C = Cσ.submatrix e.symm e.symm := by ext p q; simp [Cσ, e]
    have hDe : D = Dσ.submatrix e.symm e.symm := by ext p q; simp [Dσ, e]
    rw [hCe, hDe, submatrix_equiv_inv, submatrix_equiv_mul]
  have hfullσ : (Cσ⁻¹ * Dσ).IsRealSpecDiag :=
    (hCσ.isRealSpecDiag_inv_mul_of_posSemidef hDσ).1
  have hcard : Fintype.card (Σ l : Fin k, Fin (m l)) = Fintype.card (Fin n) := by
    simp [Fintype.card_sigma, hn]
  have hsub_full : ((Cσ⁻¹ * Dσ).submatrix e.symm e.symm).IsRealSpecDiag :=
    hfullσ_eq ▸ hfull
  have hfull_eig : hfull.eigenvalues₀ = hfullσ.eigenvalues₀ ∘ finCongr hcard.symm := by
    have h0 := eigenvalues₀_isRealSpecDiag_submatrix_equiv e.symm hcard hfullσ hsub_full
    have h1 : hfull.eigenvalues₀ = hsub_full.eigenvalues₀ := by congr 1
    exact h1.trans h0
  rw [realEigFin_def, realEigFin_def, Function.comp_apply, Function.comp_apply, hj_eq, hfull_eig,
    Function.comp_apply]
  have hcard_le : Fintype.card (Fin (m j)) ≤ Fintype.card (Σ l : Fin k, Fin (m l)) := by
    simpa [Fintype.card_sigma, hn] using hmj
  exact hCσ.eigenvalues₀_sigmaBlock_inv_mul_le hDσ j hjσ hfullσ hcard_le
    (finCongr (Fintype.card_fin (m j)).symm r)

/-- **Wang–Xi–Zhang Zero-Padded Vector Dominance (`arXiv:1611.05108v1`, Remark 2.5)**:
Zero-padding the sorted eigenvalue vector `λ(C_j⁻¹ D_j)` to `Fin n` satisfies
`(λ(C_j⁻¹ D_j), 0, ..., 0) ≤ λ(C⁻¹ D)` coordinatewise. -/
@[expose] def zeroPadEigenvalues (mj n : ℕ) (v : Fin mj → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.val < mj then v ⟨i.val, h⟩ else 0

theorem zeroPadEigenvalues_def (mj n : ℕ) (v : Fin mj → ℝ) :
    zeroPadEigenvalues mj n v = fun i ↦ if h : i.val < mj then v ⟨i.val, h⟩ else 0 := rfl

theorem zeroPad_eigenvalues₀_diagBlock_inv_mul_le {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) (hmj : ∀ j, m j ≤ n)
    {C D : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef) (hD : D.PosSemidef)
    (j : Fin k)
    (hj : ((diagBlock C m hn j)⁻¹ * diagBlock D m hn j).IsRealSpecDiag)
    (hfull : (C⁻¹ * D).IsRealSpecDiag) :
    zeroPadEigenvalues (m j) n (realEigFin hj) ≤ realEigFin hfull := by
  intro i
  rw [zeroPadEigenvalues_def]
  by_cases hi : i.val < m j
  · simp only [hi, ↓reduceDIte]
    have hcast : Fin.castLE (hmj j) ⟨i.val, hi⟩ = i := Fin.ext rfl
    have hdom := eigenvalues₀_diagBlock_inv_mul_le m hn hC hD j hj hfull (hmj j) ⟨i.val, hi⟩
    rwa [hcast] at hdom
  · simp only [hi, ↓reduceDIte]
    exact ((hC.isRealSpecDiag_inv_mul_of_posSemidef hD).2 hfull).2 _

end MainTheorems

end Papers.arxiv_1611_05108
