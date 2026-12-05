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

public import PaperLib.Analysis.Convex.WeakLogMajorization
public import PaperLib.Analysis.Matrix.BlockMajorization
public import PaperLib.Analysis.Matrix.HyperbolicPower
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Logic.Equiv.Fin.Basic
import PaperLib.Analysis.Matrix.HermitianInverse
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hyperbolic Matrices, Block Partitions, and Singular-Value Preliminaries

This module formalizes the Section 2 matrix-analytic preliminaries and block-partition
machinery for `arXiv:1611.05108v1` ("Weak log majorization and determinantal inequalities" by
Tin-Yau Tam and Pingping Zhang):

1. **Block partitions on `Fin n`**: `blockEquiv`, `blockEmb`, `diagBlock`, `directSum`, and
   `diagBlocks`, together with spectral, determinant, inverse, Loewner, and hyperbolic-power
   compatibility lemmas transferring between dependent sigma blocks and `Matrix (Fin n) (Fin n) ℂ`.
2. **Hyperbolic exponential bijection and real powers**: bijectivity of
   `exp : 𝔻_n → ℍ_n` (`exp_bijOn_isRealSpecDiag`), explicit similarity formula for `X^p`
   (`hyperbolicPow_eq_conj_diagonal`), hyperbolicity of `A * B` and `C⁻¹ * D` for positive
   definite matrices (`posDef_mul_isPosSpecDiag`, `posDef_inv_mul_isPosSpecDiag`), and the modulus
   `matrixAbs` and singular-value determinant bridge (`det_one_add_conjTranspose_mul_self`).
3. **Unit lower-triangular $L D L^*$ positivity criterion**: `posDef_of_unitLower_mul_diag` for
   certifying positive definiteness of concrete rational matrices.

## Main declarations

* `Papers.arxiv_1611_05108.blockEquiv`, `Papers.arxiv_1611_05108.blockEmb`,
  `Papers.arxiv_1611_05108.diagBlock`, `Papers.arxiv_1611_05108.directSum`,
  `Papers.arxiv_1611_05108.diagBlocks`.
* `Papers.arxiv_1611_05108.exp_bijOn_isRealSpecDiag`,
  `Papers.arxiv_1611_05108.hyperbolicPow_eq_conj_diagonal`,
  `Papers.arxiv_1611_05108.posDef_mul_isPosSpecDiag`,
  `Papers.arxiv_1611_05108.posDef_inv_mul_isPosSpecDiag`.
* `Papers.arxiv_1611_05108.matrixAbs`, `Papers.arxiv_1611_05108.singularValuesFin`,
  `Papers.arxiv_1611_05108.det_one_add_conjTranspose_mul_self`,
  `Papers.arxiv_1611_05108.posDef_of_unitLower_mul_diag`.

## Source correspondence

* `arXiv:1611.05108v1`, Section 1 (definitions of `ℂ_{n×n}`, `ℙ_n`, `|A|`, `s(A)`, `λ(A)`)
  and Section 2 (bijectivity of `exp : 𝔻_n → ℍ_n`, real powers `X^p` for `p ∈ ℝ`, and
  hyperbolicity of `A * B` and `C⁻¹ * D` for `A, B, C, D ∈ ℙ_n`).
-/

public section

noncomputable section

open Finset Matrix NormedSpace Unitary
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_1611_05108

/-! ### 1. Block Partitions on `Fin n` -/

section BlockPartitions

/-- Canonical equivalence `(Σ j : Fin k, Fin (m j)) ≃ Fin n` associated with a partition
`∑ j : Fin k, m j = n`. -/
@[expose] def blockEquiv {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) :
    (Σ j : Fin k, Fin (m j)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr hn)

theorem blockEquiv_def {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) :
    blockEquiv m hn = finSigmaFinEquiv.trans (finCongr hn) := rfl

/-- Canonical embedding of the `j`-th block index set `Fin (m j)` into `Fin n` for a partition
`∑ j : Fin k, m j = n`. -/
@[expose] def blockEmb {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) (j : Fin k) :
    Fin (m j) ↪ Fin n :=
  ⟨fun i ↦ blockEquiv m hn ⟨j, i⟩, fun a b h ↦ by
    have h1 := (blockEquiv m hn).injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2⟩

theorem blockEmb_def {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) (j : Fin k) :
    blockEmb m hn j = ⟨fun i ↦ blockEquiv m hn ⟨j, i⟩, fun a b h ↦ by
      have h1 := (blockEquiv m hn).injective h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2⟩ := rfl

@[simp, grind =]
theorem blockEmb_apply {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (j : Fin k) (i : Fin (m j)) :
    blockEmb m hn j i = blockEquiv m hn ⟨j, i⟩ := rfl

/-- The `j`-th principal diagonal block `C_j ∈ M_{m_j}(ℂ)` of `C ∈ M_n(ℂ)` partitioned according
to `∑ j : Fin k, m j = n`. -/
@[expose] def diagBlock {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (m : Fin k → ℕ)
    (hn : ∑ j : Fin k, m j = n) (j : Fin k) : Matrix (Fin (m j)) (Fin (m j)) ℂ :=
  C.submatrix (blockEmb m hn j) (blockEmb m hn j)

theorem diagBlock_def {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (m : Fin k → ℕ)
    (hn : ∑ j : Fin k, m j = n) (j : Fin k) :
    diagBlock C m hn j = C.submatrix (blockEmb m hn j) (blockEmb m hn j) := rfl

@[simp, grind =]
theorem diagBlock_apply {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (m : Fin k → ℕ)
    (hn : ∑ j : Fin k, m j = n) (j : Fin k) (a b : Fin (m j)) :
    diagBlock C m hn j a b = C (blockEquiv m hn ⟨j, a⟩) (blockEquiv m hn ⟨j, b⟩) := rfl

/-- Block direct sum `B_1 ⊕ ⋯ ⊕ B_k ∈ M_n(ℂ)` of square matrices `B_j ∈ M_{m_j}(ℂ)` along a
partition `∑ j : Fin k, m j = n`. -/
@[expose] def directSum {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.blockDiagonal' B).submatrix (blockEquiv m hn).symm (blockEquiv m hn).symm

theorem directSum_def {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    directSum m hn B =
      (Matrix.blockDiagonal' B).submatrix (blockEquiv m hn).symm (blockEquiv m hn).symm := rfl

/-- Main block-diagonal extraction `Diag C = C_1 ⊕ ⋯ ⊕ C_k ∈ M_n(ℂ)` of `C ∈ M_n(ℂ)` along a
partition `∑ j : Fin k, m j = n`. -/
@[expose] def diagBlocks {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (m : Fin k → ℕ)
    (hn : ∑ j : Fin k, m j = n) : Matrix (Fin n) (Fin n) ℂ :=
  directSum m hn (diagBlock C m hn)

theorem diagBlocks_def {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (m : Fin k → ℕ)
    (hn : ∑ j : Fin k, m j = n) :
    diagBlocks C m hn = directSum m hn (diagBlock C m hn) := rfl

@[simp]
theorem diagBlock_posDef {k n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosDef)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) (j : Fin k) :
    (diagBlock C m hn j).PosDef :=
  hC.submatrix (blockEmb m hn j).injective

@[simp]
theorem diagBlock_isHermitian {k n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.IsHermitian)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) (j : Fin k) :
    (diagBlock C m hn j).IsHermitian :=
  hC.submatrix (blockEmb m hn j)

theorem submatrix_equiv_mul {α β R : Type*} [Fintype α] [Fintype β] [NonAssocSemiring R]
    (e : β ≃ α) (A B : Matrix α α R) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e fun r ↦ A (e i) r * B r (e j)).symm

theorem submatrix_equiv_inv {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (e : β ≃ α) (A : Matrix α α R) :
    (A.submatrix e e)⁻¹ = (A⁻¹).submatrix e e := by
  by_cases hU : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [← submatrix_equiv_mul, Matrix.mul_nonsing_inv A hU, Matrix.submatrix_one_equiv e]
  · have hUsub : ¬ IsUnit (A.submatrix e e).det := by
      rwa [Matrix.det_submatrix_equiv_self e]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hU, Matrix.nonsing_inv_apply_not_isUnit _ hUsub]
    ext i j; rfl

theorem sigmaBlock_submatrix_blockEquiv {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) (j : Fin k) :
    Matrix.sigmaBlock (C.submatrix (blockEquiv m hn) (blockEquiv m hn)) j j =
      diagBlock C m hn j := by
  ext a b; rfl

theorem directSum_submatrix_blockEquiv {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    (directSum m hn B).submatrix (blockEquiv m hn) (blockEquiv m hn) =
      Matrix.blockDiagonal' B := by
  rw [directSum_def]
  ext ⟨j, a⟩ ⟨l, b⟩
  simp

theorem diagBlocks_eq_submatrix_diagSigmaBlock {k n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) :
    diagBlocks C m hn =
      (Matrix.diagSigmaBlock (C.submatrix (blockEquiv m hn) (blockEquiv m hn))).submatrix
        (blockEquiv m hn).symm (blockEquiv m hn).symm := by
  rw [diagBlocks_def, directSum_def, Matrix.diagSigmaBlock_def]
  congr 1

theorem directSum_posDef_iff {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    (directSum m hn B).PosDef ↔ ∀ j : Fin k, (B j).PosDef := by
  rw [directSum_def, ← Matrix.posDef_blockDiagonal'_iff_posDef B]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (blockEquiv m hn).symm.injective⟩
  have heq : Matrix.blockDiagonal' B =
      ((Matrix.blockDiagonal' B).submatrix (blockEquiv m hn).symm
        (blockEquiv m hn).symm).submatrix (blockEquiv m hn) (blockEquiv m hn) := by
    ext ⟨j, a⟩ ⟨l, b⟩; simp
  rw [heq]
  exact h.submatrix (blockEquiv m hn).injective

@[simp]
theorem directSum_one {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n) :
    directSum m hn (fun _ ↦ (1 : Matrix (Fin (m _)) (Fin (m _)) ℂ)) = 1 := by
  have hbd : (fun j : Fin k ↦ (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ)) =
      (1 : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) := rfl
  rw [directSum_def, hbd, Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

@[simp]
theorem directSum_add {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    directSum m hn (fun j ↦ A j + B j) = directSum m hn A + directSum m hn B := by
  have hadd : (fun j ↦ A j + B j) = A + B := funext fun _ ↦ rfl
  rw [directSum_def, directSum_def, directSum_def, hadd, Matrix.blockDiagonal'_add]
  ext i j; rfl

@[simp]
theorem directSum_mul {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    directSum m hn (fun j ↦ A j * B j) = directSum m hn A * directSum m hn B := by
  rw [directSum_def, directSum_def, directSum_def, Matrix.blockDiagonal'_mul, submatrix_equiv_mul]

@[simp]
theorem directSum_conjTranspose {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    (directSum m hn A)ᴴ = directSum m hn (fun j ↦ (A j)ᴴ) := by
  rw [directSum_def, directSum_def, Matrix.conjTranspose_submatrix]
  congr 1
  ext ⟨j, a⟩ ⟨l, b⟩
  simp only [conjTranspose_apply, blockDiagonal'_apply]
  by_cases hjl : j = l
  · subst hjl; simp
  · have hlj : l ≠ j := fun h ↦ hjl h.symm
    simp [hjl, hlj]

@[simp]
theorem det_directSum {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ) :
    (directSum m hn B).det = ∏ j : Fin k, (B j).det := by
  rw [directSum_def, Matrix.det_submatrix_equiv_self]
  have hbd : Matrix.diagSigmaBlock (Matrix.blockDiagonal' B) = Matrix.blockDiagonal' B := by
    rw [Matrix.diagSigmaBlock_def]; congr 1; funext j; ext a b; simp
  rw [← hbd, Matrix.det_diagSigmaBlock]
  refine Finset.prod_congr rfl fun j _ ↦ congrArg Matrix.det ?_
  ext a b; simp

theorem directSum_inv {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ)
    (hB : ∀ j : Fin k, IsUnit (B j).det) :
    (directSum m hn B)⁻¹ = directSum m hn (fun j ↦ (B j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← directSum_mul]
  have h1 : (fun j ↦ B j * (B j)⁻¹) = (fun j ↦ (1 : Matrix (Fin (m j)) (Fin (m j)) ℂ)) :=
    funext fun j ↦ Matrix.mul_nonsing_inv (B j) (hB j)
  rw [h1, directSum_one]

theorem directSum_le_directSum {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {A B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ} (hab : ∀ j : Fin k, A j ≤ B j) :
    directSum m hn A ≤ directSum m hn B := by
  have hdiff : directSum m hn B - directSum m hn A = directSum m hn (fun j ↦ B j - A j) := by
    rw [directSum_def, directSum_def, directSum_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
    split_ifs <;> simp
  rw [Matrix.le_iff, hdiff]
  have hpsd : ∀ j : Fin k, (B j - A j).PosSemidef := fun j ↦ Matrix.le_iff.mp (hab j)
  have hblk_psd : (Matrix.blockDiagonal' (fun j ↦ B j - A j)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun y ↦ ?_⟩
    · ext ⟨j, a⟩ ⟨l, b⟩
      simp only [conjTranspose_apply, Matrix.blockDiagonal'_apply]
      by_cases hjl : j = l
      · subst hjl; simpa using (hpsd j).isHermitian.apply a b
      · have hlj : l ≠ j := fun h ↦ hjl h.symm
        simp [hjl, hlj]
    · have hsum : star y ⬝ᵥ Matrix.blockDiagonal' (fun j ↦ B j - A j) *ᵥ y =
          ∑ j : Fin k,
            star (fun a : Fin (m j) ↦ y ⟨j, a⟩) ⬝ᵥ
              (B j - A j) *ᵥ (fun a : Fin (m j) ↦ y ⟨j, a⟩) := by
        simp only [dotProduct, mulVec, Matrix.blockDiagonal'_apply, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single j
          (fun l _ hlj ↦ Finset.sum_eq_zero fun b _ ↦ by
            by_cases h : j = l
            · exact absurd h.symm hlj
            · simp [h])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        exact Finset.sum_congr rfl fun b _ ↦ by simp
      rw [hsum]
      exact Finset.sum_nonneg fun j _ ↦ (hpsd j).dotProduct_mulVec_nonneg _
  rw [directSum_def]
  exact hblk_psd.submatrix (blockEquiv m hn).symm

theorem isPosSpecDiag_directSum {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {X : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hX : ∀ j : Fin k, (X j).IsPosSpecDiag) :
    (directSum m hn X).IsPosSpecDiag := by
  obtain ⟨S, d, hS, hd, hEq⟩ := Matrix.IsPosSpecDiag.blockDiagonal' hX
  let e := (blockEquiv m hn).symm
  have hSe : IsUnit (S.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]; exact hS
  refine ⟨S.submatrix e e, d ∘ e, hSe, fun i ↦ hd (e i), ?_⟩
  rw [directSum_def, hEq, submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_inv]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [e]
  · simp [hij]

theorem hyperbolicPow_directSum {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {X : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ}
    (hX : ∀ j : Fin k, (X j).IsPosSpecDiag) (p : ℝ) :
    Matrix.hyperbolicPow (directSum m hn X) p =
      directSum m hn (fun j ↦ Matrix.hyperbolicPow (X j) p) := by
  have hblk : (Matrix.blockDiagonal' X).IsPosSpecDiag := Matrix.IsPosSpecDiag.blockDiagonal' hX
  obtain ⟨S, d, hS, hd, hEq⟩ := hblk
  have hblk' : (Matrix.blockDiagonal' X).IsPosSpecDiag := ⟨S, d, hS, hd, hEq⟩
  let e := (blockEquiv m hn).symm
  have hSe : IsUnit (S.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]; exact hS
  have hSubEq : directSum m hn X =
      (S.submatrix e e) * diagonal (fun i ↦ ((d ∘ e) i : ℂ)) * (S.submatrix e e)⁻¹ := by
    rw [directSum_def, hEq, submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [e]
    · simp [hij]
  have hHyp : (directSum m hn X).IsPosSpecDiag := ⟨S.submatrix e e, d ∘ e, hSe, fun i ↦ hd (e i),
    hSubEq⟩
  rw [hHyp.hyperbolicPow_eq_conj_diagonal hSe (fun i ↦ hd (e i)) hSubEq p,
    directSum_def, ← Matrix.IsPosSpecDiag.blockDiagonal'_hyperbolicPow hX p,
    hblk'.hyperbolicPow_eq_conj_diagonal hS hd hEq p, submatrix_equiv_mul, submatrix_equiv_mul,
    submatrix_equiv_inv]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [e]
  · simp [hij]

theorem decSort_comp_equiv {N M : ℕ} (e : Fin N ≃ Fin M) (hNM : M = N) (u : Fin M → ℝ) :
    TauCeti.decSort (u ∘ e) = TauCeti.decSort u ∘ finCongr hNM.symm := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_perm_decSort u
  have hu_eq : u = TauCeti.decSort u ∘ π.symm := by
    ext j
    have h1 := congrFun hπ (π.symm j)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h1.symm
  let σ : Equiv.Perm (Fin N) := (e.trans π.symm).trans (finCongr hNM)
  have hcomp : u ∘ e = (TauCeti.decSort u ∘ finCongr hNM.symm) ∘ σ := by
    ext i
    change u (e i) = TauCeti.decSort u (finCongr hNM.symm (finCongr hNM (π.symm (e i))))
    rw [finCongr_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    exact congrFun hu_eq (e i)
  have hanti : Antitone (TauCeti.decSort u ∘ finCongr hNM.symm) :=
    fun _ _ hab ↦ TauCeti.decSort_antitone u hab
  rw [hcomp, TauCeti.decSort_comp_perm, TauCeti.decSort_eq_self_of_antitone hanti]

theorem eigenvalues₀_isRealSpecDiag_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) (hcard : Fintype.card α = Fintype.card β)
    {Y : Matrix α α ℂ} (hY : Y.IsRealSpecDiag)
    (hYe : (Y.submatrix e e).IsRealSpecDiag) :
    hYe.eigenvalues₀ = hY.eigenvalues₀ ∘ finCongr hcard.symm := by
  obtain ⟨S, d, hS, hEq⟩ := hY
  have hY' : Y.IsRealSpecDiag := ⟨S, d, hS, hEq⟩
  have hSe : IsUnit (S.submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]; exact hS
  have hEqe : Y.submatrix e e =
      (S.submatrix e e) * diagonal (fun i ↦ ((d ∘ e) i : ℂ)) * (S.submatrix e e)⁻¹ := by
    rw [hEq, submatrix_equiv_mul, submatrix_equiv_mul, submatrix_equiv_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hYe.eigenvalues₀_eq_of_conj_diagonal hSe hEqe,
    hY'.eigenvalues₀_eq_of_conj_diagonal hS hEq]
  let f : Fin (Fintype.card β) ≃ Fin (Fintype.card α) :=
    ((Fintype.equivFin β).symm.trans e).trans (Fintype.equivFin α)
  have hfn : (d ∘ e) ∘ (Fintype.equivFin β).symm =
      (d ∘ (Fintype.equivFin α).symm) ∘ f := by
    ext i; simp [f]
  change TauCeti.decSort ((d ∘ e) ∘ (Fintype.equivFin β).symm) = _
  rw [hfn]
  exact decSort_comp_equiv f hcard _

theorem eigenvalues₀_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) (hcard : Fintype.card α = Fintype.card β)
    {X : Matrix α α ℂ} (hX : X.IsPosSpecDiag)
    (hXe : (X.submatrix e e).IsPosSpecDiag) :
    hXe.eigenvalues₀ = hX.eigenvalues₀ ∘ finCongr hcard.symm :=
  eigenvalues₀_isRealSpecDiag_submatrix_equiv e hcard hX.isRealSpecDiag hXe.isRealSpecDiag

theorem eigenvalues₀_isHermitian_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) (hcard : Fintype.card α = Fintype.card β)
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    (hA.submatrix e).eigenvalues₀ = hA.eigenvalues₀ ∘ finCongr hcard.symm := by
  rw [← hA.isRealSpecDiag_eigenvalues₀_eq, ← (hA.submatrix e).isRealSpecDiag_eigenvalues₀_eq]
  exact eigenvalues₀_isRealSpecDiag_submatrix_equiv e hcard hA.isRealSpecDiag
    (hA.submatrix e).isRealSpecDiag

/-- Canonical nonincreasing `Fin n`-indexed real eigenvalue tuple of a real-spectrum
diagonalizable matrix `Y : Matrix (Fin n) (Fin n) ℂ`. -/
@[expose] def realEigFin {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsRealSpecDiag) :
    Fin n → ℝ :=
  hY.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm

theorem realEigFin_def {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsRealSpecDiag) :
    realEigFin hY = hY.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm := rfl

theorem realEigFin_antitone {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsRealSpecDiag) :
    Antitone (realEigFin hY) :=
  fun _ _ hab ↦ hY.eigenvalues₀_antitone hab

theorem realEigFin_eq_of_conj_diagonal {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y.IsRealSpecDiag) {S : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℝ}
    (hS : IsUnit S.det) (hEq : Y = S * diagonal (fun i ↦ (d i : ℂ)) * S⁻¹) :
    realEigFin hY = TauCeti.decSort d := by
  rw [realEigFin_def, hY.eigenvalues₀_eq_of_conj_diagonal hS hEq]
  have h0 := decSort_comp_equiv (Fintype.equivFin (Fin n)) (Fintype.card_fin n)
    (d ∘ (Fintype.equivFin (Fin n)).symm)
  have hcomp : (d ∘ (Fintype.equivFin (Fin n)).symm) ∘ Fintype.equivFin (Fin n) = d := by
    ext i; simp
  rw [hcomp] at h0
  exact h0.symm

/-- Canonical nonincreasing `Fin n`-indexed positive eigenvalue tuple of a hyperbolic matrix
`X : Matrix (Fin n) (Fin n) ℂ`. -/
@[expose] def eigFin {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsPosSpecDiag) :
    Fin n → ℝ :=
  hX.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm

theorem eigFin_def {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsPosSpecDiag) :
    eigFin hX = hX.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm := rfl

theorem eigFin_antitone {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsPosSpecDiag) :
    Antitone (eigFin hX) :=
  fun _ _ hab ↦ hX.eigenvalues₀_antitone hab

theorem eigFin_pos {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsPosSpecDiag) (i : Fin n) :
    0 < eigFin hX i :=
  hX.eigenvalues₀_pos _

theorem eigFin_eq_realEigFin {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsPosSpecDiag) :
    eigFin hX = realEigFin hX.isRealSpecDiag := rfl

theorem eigFin_eq_of_conj_diagonal {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsPosSpecDiag) {S : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℝ}
    (hS : IsUnit S.det) (hEq : X = S * diagonal (fun i ↦ (d i : ℂ)) * S⁻¹) :
    eigFin hX = TauCeti.decSort d :=
  realEigFin_eq_of_conj_diagonal hX.isRealSpecDiag hS hEq

theorem det_one_add_hyperbolicPow_eq_prod {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsPosSpecDiag) (p : ℝ) :
    (1 + Matrix.hyperbolicPow X p).det = ∏ i : Fin n, ((1 + eigFin hX i ^ p : ℝ) : ℂ) := by
  rw [hX.det_one_add_hyperbolicPow p]
  refine (Fintype.prod_equiv (finCongr (Fintype.card_fin n).symm)
    (fun i : Fin n ↦ ((1 + eigFin hX i ^ p : ℝ) : ℂ))
    (fun j : Fin (Fintype.card (Fin n)) ↦ ((1 + hX.eigenvalues₀ j ^ p : ℝ) : ℂ))
    fun i ↦ rfl).symm

theorem det_eq_prod_eigFin {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsPosSpecDiag) :
    X.det = ∏ i : Fin n, (eigFin hX i : ℂ) := by
  obtain ⟨S, d, hS, hd, hEq⟩ := hX
  have hX' : X.IsPosSpecDiag := ⟨S, d, hS, hd, hEq⟩
  rw [eigFin_eq_of_conj_diagonal hX' hS hEq, TauCeti.decSort_eq_comp_sortDesc]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hprod1 : (∏ i : Fin n, (d (Tuple.sortDesc d i) : ℂ)) = ∏ i : Fin n, (d i : ℂ) :=
    Fintype.prod_equiv (Tuple.sortDesc d) (fun i ↦ (d (Tuple.sortDesc d i) : ℂ))
      (fun i ↦ (d i : ℂ)) fun _ ↦ rfl
  rw [hprod1, hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    mul_comm (S.det * (diagonal _).det) S.det⁻¹, ← mul_assoc, inv_mul_cancel₀ hS.ne_zero,
    one_mul, Matrix.det_diagonal]
  rfl

/-- Canonical nonincreasing `Fin n`-indexed real eigenvalue tuple of a Hermitian matrix
`A : Matrix (Fin n) (Fin n) ℂ`. -/
@[expose] def hermEigFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Fin n → ℝ :=
  hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm

theorem hermEigFin_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    hermEigFin hA = hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm := rfl

theorem hermEigFin_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Antitone (hermEigFin hA) :=
  fun _ _ hab ↦ hA.eigenvalues₀_antitone hab

theorem hermEigFin_eq_realEigFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    hermEigFin hA = realEigFin hA.isRealSpecDiag := by
  rw [hermEigFin_def, realEigFin_def, hA.isRealSpecDiag_eigenvalues₀_eq]

theorem hermEigFin_eq_eigFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    hermEigFin hA.isHermitian = eigFin hA.isPosSpecDiag :=
  hermEigFin_eq_realEigFin hA.isHermitian

theorem hermEigFin_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (i : Fin n) :
    hermEigFin hA.inv.isHermitian i = (hermEigFin hA.isHermitian (Fin.revPerm i))⁻¹ := by
  simp only [hermEigFin_def, Function.comp_apply, Matrix.PosDef.eigenvalues₀_inv hA,
    Matrix.IsHermitian.eigenvaluesInc_def]
  congr 2
  ext
  simp

theorem det_eq_prod_hermEigFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    A.det = ∏ i : Fin n, (hermEigFin hA i : ℂ) := by
  rw [hermEigFin_eq_realEigFin hA]
  obtain ⟨S, d, hS, hEq⟩ := hA.isRealSpecDiag
  have hY' : A.IsRealSpecDiag := ⟨S, d, hS, hEq⟩
  rw [realEigFin_eq_of_conj_diagonal hY' hS hEq, TauCeti.decSort_eq_comp_sortDesc]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hprod1 : (∏ i : Fin n, (d (Tuple.sortDesc d i) : ℂ)) = ∏ i : Fin n, (d i : ℂ) :=
    Fintype.prod_equiv (Tuple.sortDesc d) (fun i ↦ (d (Tuple.sortDesc d i) : ℂ))
      (fun i ↦ (d i : ℂ)) fun _ ↦ rfl
  rw [hprod1, hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    mul_comm (S.det * (diagonal _).det) S.det⁻¹, ← mul_assoc, inv_mul_cancel₀ hS.ne_zero,
    one_mul, Matrix.det_diagonal]
  rfl

theorem hermEigFin_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B) :
    hermEigFin hA ≤ hermEigFin hB :=
  fun _ ↦ hA.eigenvalues₀_le_of_le hB hab _

end BlockPartitions

/-! ### 2. Hyperbolic Exponential Bijection, Real Powers, and Singular Values -/

section HyperbolicAndSingularValues

/-- **Exponential bijection (`arXiv:1611.05108v1`, Section 2)**: for every `n : ℕ`, the matrix
exponential is a bijection from real-spectrum diagonalizable matrices `𝔻_n` onto hyperbolic
matrices `ℍ_n`. -/
theorem exp_bijOn_isRealSpecDiag (n : ℕ) :
    Set.BijOn (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      {Y | Y.IsRealSpecDiag} {X | X.IsPosSpecDiag} :=
  Matrix.exp_bijOn_isRealSpecDiag

/-- **Explicit similarity formula for real powers (`arXiv:1611.05108v1`, Section 2)**: if
`X = S * diagonal ξ * S⁻¹` with `S` nonsingular and `ξ i > 0`, then
`X^p = S * diagonal (fun i ↦ ξ i ^ p) * S⁻¹` for every `p : ℝ`. -/
theorem hyperbolicPow_eq_conj_diagonal {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsPosSpecDiag) {S : Matrix (Fin n) (Fin n) ℂ} {ξ : Fin n → ℝ}
    (hS : IsUnit S.det) (hξ : ∀ i, 0 < ξ i)
    (hEq : X = S * diagonal (fun i ↦ (ξ i : ℂ)) * S⁻¹) (p : ℝ) :
    Matrix.hyperbolicPow X p = S * diagonal (fun i ↦ ((ξ i ^ p : ℝ) : ℂ)) * S⁻¹ :=
  hX.hyperbolicPow_eq_conj_diagonal hS hξ hEq p

/-- **Product of positive definite matrices (`arXiv:1611.05108v1`, Section 2)**: if `A, B ∈ ℙ_n`,
then `A * B ∈ ℍ_n`. -/
theorem posDef_mul_isPosSpecDiag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (A * B).IsPosSpecDiag :=
  hA.isPosSpecDiag_mul hB

/-- **Inverse-product hyperbolicity (`arXiv:1611.05108v1`, Section 2)**: if `C, D ∈ ℙ_n`, then
`C⁻¹ * D ∈ ℍ_n`. -/
theorem posDef_inv_mul_isPosSpecDiag {n : ℕ} {C D : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosDef) (hD : D.PosDef) : (C⁻¹ * D).IsPosSpecDiag :=
  hC.isPosSpecDiag_inv_mul hD

/-- Positive semidefinite matrix modulus `|A| = (A^* A)^{1/2}` (`arXiv:1611.05108v1`, Section 1). -/
@[expose] def matrixAbs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt (Aᴴ * A)

theorem matrixAbs_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixAbs A = CFC.sqrt (Aᴴ * A) := rfl

theorem matrixAbs_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixAbs A * matrixAbs A = Aᴴ * A := by
  rw [matrixAbs_def]
  exact CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg

theorem matrixAbs_posDef_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A.det) : (matrixAbs A).PosDef := by
  have hgram : (Aᴴ * A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
    refine ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
    have hU : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hAx : A *ᵥ x ≠ 0 := by
      rw [← Matrix.mulVec_zero A]
      exact (Matrix.mulVec_injective_of_isUnit hU).ne hx
    have hdot : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≠ 0 :=
      (dotProduct_star_self_eq_zero).not.mpr hAx
    have hquad : star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [hquad]
    exact lt_of_le_of_ne (by simpa only [← hquad] using hpsd.dotProduct_mulVec_nonneg x) hdot.symm
  rw [matrixAbs_def, CFC.sqrt_eq_rpow]
  exact hgram.rpow_half_posDef

theorem hyperbolicPow_matrixAbs_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A.det) :
    Matrix.hyperbolicPow (matrixAbs A) 2 = Aᴴ * A := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, (matrixAbs_posDef_of_isUnit hA).isPosSpecDiag.hyperbolicPow_natCast, sq, matrixAbs_sq]

/-- Sorted nonincreasing tuple `s(A) = (s_1(A), ..., s_n(A))` of singular values of
`A ∈ M_n(ℂ)` (`arXiv:1611.05108v1`, Section 1). -/
@[expose] def singularValuesFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℝ :=
  fun i ↦ A.toEuclideanLin.singularValues i.val

theorem singularValuesFin_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    singularValuesFin A = fun i ↦ A.toEuclideanLin.singularValues i.val := rfl

theorem singularValuesFin_pos_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A.det) (i : Fin n) : 0 < singularValuesFin A i := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  have hnonneg : 0 ≤ singularValuesFin A i := A.toEuclideanLin.singularValues_nonneg i.val
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hi0 : A.toEuclideanLin.singularValues i.val = 0 := by
    simpa [singularValuesFin_def] using h0.symm
  have hdet : A.det = 0 := by
    rw [hSVD, det_mul, det_mul, det_diagonal]
    have hprod : (∏ j : Fin n, ((A.toEuclideanLin.singularValues j.val : ℝ) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi0])
    simp [hprod]
  exact hA.ne_zero hdet

theorem det_one_add_conjTranspose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 + Aᴴ * A).det = ∏ i : Fin n, ((1 + singularValuesFin A i ^ 2 : ℝ) : ℂ) := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let d : Fin n → ℝ := fun i ↦ A.toEuclideanLin.singularValues i.val
  have hgram : Aᴴ * A = (star V : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ ((d i ^ 2 : ℝ) : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ) := by
    have hA' : A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        (V : Matrix (Fin n) (Fin n) ℂ) := hA
    calc Aᴴ * A
        = (star V : Matrix (Fin n) (Fin n) ℂ) * (diagonal (fun i ↦ (d i : ℂ)))ᴴ *
            ((star U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
            diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ) := by
              conv_lhs => rw [hA']
              simp only [conjTranspose_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
      _ = (star V : Matrix (Fin n) (Fin n) ℂ) *
            (diagonal (fun i ↦ (d i : ℂ)) * diagonal (fun i ↦ (d i : ℂ))) *
            (V : Matrix (Fin n) (Fin n) ℂ) := by
              have hU1 : (star U : Matrix (Fin n) (Fin n) ℂ) *
                  (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
              have hdiag_herm : (diagonal (fun i ↦ (d i : ℂ)))ᴴ =
                  diagonal (fun i ↦ (d i : ℂ)) := by
                ext i j
                by_cases hij : i = j
                · subst hij; simp
                · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
              rw [hU1, Matrix.mul_one, hdiag_herm]
              simp only [Matrix.mul_assoc]
      _ = (star V : Matrix (Fin n) (Fin n) ℂ) *
            diagonal (fun i ↦ ((d i ^ 2 : ℝ) : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ) := by
              congr 2
              rw [diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij; simp [sq]
              · simp [hij]
  have hV_unit : IsUnit (V : Matrix (Fin n) (Fin n) ℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit V).map (Submonoid.subtype _))
  have hV_inv : ((V : Matrix (Fin n) (Fin n) ℂ))⁻¹ = (star V : Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.inv_eq_right_inv (by simp)
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = (star V : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun _ ↦ (1 : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
    exact (Unitary.coe_star_mul_self V).symm
  have hsum : 1 + Aᴴ * A = (star V : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i ↦ ((1 + d i ^ 2 : ℝ) : ℂ)) * (V : Matrix (Fin n) (Fin n) ℂ) := by
    rw [h1, hgram]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_add]
    congr 1
    rw [← Matrix.add_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsum, det_mul, det_mul, ← hV_inv, det_nonsing_inv, Ring.inverse_eq_inv,
    mul_assoc (V : Matrix (Fin n) (Fin n) ℂ).det⁻¹ (diagonal _).det,
    mul_comm (diagonal _).det (V : Matrix (Fin n) (Fin n) ℂ).det, ← mul_assoc,
    inv_mul_cancel₀ hV_unit.ne_zero, one_mul, det_diagonal]
  rfl

theorem prod_det_one_add_sq_le_of_singularValues_weaklyLogSubmajorizedBy {k n : ℕ}
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (B : ∀ j : Fin k, Matrix (Fin (m j)) (Fin (m j)) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hlog : Convex.WeaklyLogSubmajorizedBy
      (singularValuesFin (directSum m hn B)) (singularValuesFin M)) :
    ∏ j : Fin k, (1 + (B j)ᴴ * (B j)).det ≤ (1 + Mᴴ * M).det := by
  have hreal := hlog.prod_one_add_rpow_le (p := 2) (by norm_num)
  have htwo : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x ↦ by norm_num
  simp_rw [htwo] at hreal
  have hdir : 1 + (directSum m hn B)ᴴ * (directSum m hn B) =
      directSum m hn (fun j ↦ 1 + (B j)ᴴ * (B j)) := by
    rw [directSum_conjTranspose, ← directSum_mul, ← directSum_one m hn, ← directSum_add]
  have hlhs : (∏ j : Fin k, (1 + (B j)ᴴ * (B j)).det) =
      ((∏ i : Fin n, (1 + singularValuesFin (directSum m hn B) i ^ 2 : ℝ) : ℝ) : ℂ) := by
    rw [← det_directSum m hn, ← hdir, det_one_add_conjTranspose_mul_self]
    push_cast
    rfl
  have hrhs : (1 + Mᴴ * M).det =
      ((∏ i : Fin n, (1 + singularValuesFin M i ^ 2 : ℝ) : ℝ) : ℂ) := by
    rw [det_one_add_conjTranspose_mul_self]
    push_cast
    rfl
  rw [hlhs, hrhs, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact hreal

end HyperbolicAndSingularValues

/-! ### 3. Unit Lower-Triangular $L D L^*$ Positivity Criterion -/

section UnitLowerLDL

/-- A square complex matrix `M = L * diagonal d * Lᴴ` with unit lower-triangular `L` and
strictly positive real diagonal `d` is positive definite. -/
theorem posDef_of_unitLower_mul_diag {n : ℕ}
    {M L : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℝ}
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0)
    (hd : ∀ i : Fin n, 0 < d i)
    (hM : M = L * diagonal (fun i ↦ (d i : ℂ)) * Lᴴ) :
    M.PosDef := by
  have hU : IsUnit L := by
    have hdet : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L (fun i j hij ↦ hL_tri i j hij)]
      exact Finset.prod_eq_one fun i _ ↦ hL_diag i
    exact (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hdet]; exact isUnit_one)
  have hD : (diagonal (fun i ↦ (d i : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ RCLike.ofReal_pos.mpr (hd i)
  have hconj := (hU.posDef_star_right_conjugate_iff (x := diagonal (fun i ↦ (d i : ℂ)))).mpr hD
  simpa only [hM, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc] using hconj

end UnitLowerLDL

end Papers.arxiv_1611_05108
