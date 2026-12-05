module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingde Dai, "Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports",
arXiv:1608.00208 (v1), https://arxiv.org/abs/1608.00208. Original paper copyright (c) 2016 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.IntegerLattice

/-!
# Factorization of Integral Matrices

This module formalizes Section 3 (and the corresponding appendix proofs) of Xingde Dai,
*Equations For Parseval's Frame Wavelets In $L^2(\mathbb{R}^d)$ With Compact Supports*
(`arXiv:1608.00208v1`, https://arxiv.org/abs/1608.00208).

It develops unimodular integer matrices, integral similarity, elementary matrices (`deltaMat`,
`swapMat`, `signMat`, `doubleMat`) and their multiplication and column-action laws, the positive
lower-triangular decomposition of nonsingular integer matrices, generation of unimodular matrices
by elementary generators, and the two-step factorizations of integer matrices of determinant `±2`.

## Main declarations

* `Papers.arxiv_1608_00208.lastFin`: the last index `d - 1` in `Fin d` when `[NeZero d]`.
* `Papers.arxiv_1608_00208.IsUnimodularInt`: integral square matrices of determinant `±1`.
* `Papers.arxiv_1608_00208.IntegrallySimilarBy`,
  `Papers.arxiv_1608_00208.IntegrallySimilar`: integral
  similarity `C = S * B * S⁻¹` via a unimodular integer matrix `S`.
* `Papers.arxiv_1608_00208.deltaMat`, `Papers.arxiv_1608_00208.swapMat`,
  `Papers.arxiv_1608_00208.signMat`,
  `Papers.arxiv_1608_00208.doubleMat`: elementary matrices and matrix
  units.
* `Papers.arxiv_1608_00208.elemGenSet`,
  `Papers.arxiv_1608_00208.IsElemGenProd`: the elementary generator
  set `𝔊` and finite products of its elements.
* `Papers.arxiv_1608_00208.IsPosLowerTriangular`,
  `Papers.arxiv_1608_00208.exists_posLowerTriangular_mul_elemGenProd`: positive lower-triangular
  factorization `B = L * V` of nonsingular integer matrices.
* `Papers.arxiv_1608_00208.isElemGenProd_of_isUnimodularInt`:
  generation of unimodular integer matrices
  by `elemGenSet`.
* `Papers.arxiv_1608_00208.IsPrefixZeroOneVec`, `Papers.arxiv_1608_00208.lowerRowMat`,
  `Papers.arxiv_1608_00208.bottomRowMat`,
  `Papers.arxiv_1608_00208.exists_det_two_factorizations`:
  factorizations of integer matrices with `|det B| = 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1608.00208v1`), Section 3
(`\label{ss:Matrices}`) and Appendix:
* `\label{lem:prmat}`, `\label{eq:magic}`, `\label{eq:f2}`:
  `Papers.arxiv_1608_00208.deltaMat_mul_deltaMat`,
  `Papers.arxiv_1608_00208.inv_one_add_deltaMat`,
  `Papers.arxiv_1608_00208.col_mul_one_add_deltaMat_eq`,
  `Papers.arxiv_1608_00208.col_mul_one_sub_deltaMat_eq`, `Papers.arxiv_1608_00208.inv_signMat`,
  `Papers.arxiv_1608_00208.col_mul_signMat_eq`, `Papers.arxiv_1608_00208.swapMat_comm`,
  `Papers.arxiv_1608_00208.inv_swapMat`, `Papers.arxiv_1608_00208.col_mul_swapMat_left`,
  `Papers.arxiv_1608_00208.col_mul_swapMat_right`, `Papers.arxiv_1608_00208.inv_doubleMat_real`,
  `Papers.arxiv_1608_00208.not_exists_doubleMat_mul_eq_one`,
  `Papers.arxiv_1608_00208.col_mul_doubleMat_eq`.
* `\label{lem:LV}`: `Papers.arxiv_1608_00208.IsPosLowerTriangular`,
  `Papers.arxiv_1608_00208.exists_posLowerTriangular_mul_elemGenProd`.
* `\label{lem:see0}`: `Papers.arxiv_1608_00208.isElemGenProd_of_isUnimodularInt`.
* `\label{prop:see02}`, `\label{eq:prop3.1eq1}`, `\label{eq:prop3.1eq2}`, `\label{eq:prop3.1eq3}`:
  `Papers.arxiv_1608_00208.IsPrefixZeroOneVec`, `Papers.arxiv_1608_00208.lowerRowMat`,
  `Papers.arxiv_1608_00208.bottomRowMat`, `Papers.arxiv_1608_00208.inv_lowerRowMat`,
  `Papers.arxiv_1608_00208.swapMat_mul_lowerRowMat_mul_swapMat`,
  `Papers.arxiv_1608_00208.exists_det_two_factorizations`.

## Formalization notes

None on the Section 3 statements formalized here. (Inside the source proof of Proposition 3.1 on
lines 479 and 487–492 of `main.tex`, the auxiliary row vector display prints `2` at coordinate `p`
and the backward elimination display starts at index `2` rather than `1`; the formal proof handles
all indices `< p` uniformly.)
-/

@[expose] public section

namespace Papers.arxiv_1608_00208

open Matrix

/-! ### Last coordinate, unimodular matrices, and integral similarity -/

section BasicDefs

/-- The last index `d - 1` of `Fin d` when `d ≠ 0`. -/
def lastFin (d : ℕ) [NeZero d] : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩

/-- Definitional equation for `lastFin`. -/
theorem lastFin_def (d : ℕ) [NeZero d] :
    lastFin d = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ := rfl

/-- Natural value of `lastFin d`. -/
@[simp, grind =] theorem val_lastFin (d : ℕ) [NeZero d] : (lastFin d : ℕ) = d - 1 := rfl

/-- Every index in `Fin d` is at most `lastFin d`. -/
theorem le_lastFin {d : ℕ} [NeZero d] (i : Fin d) : i ≤ lastFin d := Nat.le_pred_of_lt i.isLt

/-- Every index in `Fin d` either equals `lastFin d` or is strictly smaller than `lastFin d`. -/
theorem eq_lastFin_or_lt {d : ℕ} [NeZero d] (i : Fin d) : i = lastFin d ∨ i < lastFin d :=
  eq_or_lt_of_le (le_lastFin i)

/-- When `2 ≤ d`, `0 < lastFin d` in `Fin d`. -/
theorem zero_lt_lastFin {d : ℕ} [NeZero d] (hd : 2 ≤ d) : (0 : Fin d) < lastFin d := by
  change 0 < d - 1; omega

/-- A square integer matrix `M` is *unimodular* (`M ∈ 𝔐`) if `|det M| = 1`. -/
def IsUnimodularInt {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : Prop := M.det.natAbs = 1

/-- Definitional equation for `IsUnimodularInt`. -/
theorem isUnimodularInt_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    IsUnimodularInt M = (M.det.natAbs = 1) := rfl

/-- Characterization of `IsUnimodularInt`. -/
@[simp, grind =] theorem isUnimodularInt_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} :
    IsUnimodularInt M ↔ M.det.natAbs = 1 := Iff.rfl

/-- A square integer matrix is unimodular if and only if its determinant is `1` or `-1`. -/
theorem isUnimodularInt_iff_det {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} :
    IsUnimodularInt M ↔ M.det = 1 ∨ M.det = -1 := by
  rw [isUnimodularInt_iff, Int.natAbs_eq_iff, Nat.cast_one]

/-- A square integer matrix is unimodular if and only if its determinant is a unit in `ℤ`. -/
theorem isUnimodularInt_iff_isUnit_det {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} :
    IsUnimodularInt M ↔ IsUnit M.det := by rw [isUnimodularInt_iff_det, Int.isUnit_iff]

/-- A unimodular integer matrix has unit determinant. -/
theorem IsUnimodularInt.isUnit_det {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : IsUnit M.det := isUnimodularInt_iff_isUnit_det.mp hM

/-- A unimodular integer matrix has nonzero determinant. -/
theorem IsUnimodularInt.det_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : M.det ≠ 0 := hM.isUnit_det.ne_zero

/-- The identity matrix is unimodular. -/
theorem isUnimodularInt_one {d : ℕ} : IsUnimodularInt (1 : Matrix (Fin d) (Fin d) ℤ) := by simp

/-- Products of unimodular integer matrices are unimodular. -/
theorem IsUnimodularInt.mul {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) (hN : IsUnimodularInt N) : IsUnimodularInt (M * N) := by
  rw [isUnimodularInt_iff, Matrix.det_mul, Int.natAbs_mul, hM, hN, mul_one]

/-- The transpose of a unimodular integer matrix is unimodular. -/
theorem IsUnimodularInt.transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : IsUnimodularInt Mᵀ := by simpa using hM

/-- A matrix is unimodular if and only if its transpose is unimodular. -/
theorem isUnimodularInt_transpose_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} :
    IsUnimodularInt Mᵀ ↔ IsUnimodularInt M := by simp

/-- Negation preserves unimodularity. -/
theorem IsUnimodularInt.neg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : IsUnimodularInt (-M) := by
  rw [isUnimodularInt_iff, Matrix.det_neg, Fintype.card_fin, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  exact hM

/-- A unimodular matrix times its nonsingular inverse is the identity. -/
theorem IsUnimodularInt.mul_inv_cancel {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM.isUnit_det

/-- The nonsingular inverse of a unimodular matrix times the matrix is the identity. -/
theorem IsUnimodularInt.inv_mul_cancel {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM.isUnit_det

/-- The nonsingular inverse of a unimodular integer matrix is unimodular. -/
theorem IsUnimodularInt.inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : IsUnimodularInt M⁻¹ :=
  isUnimodularInt_iff_isUnit_det.mpr (Matrix.isUnit_nonsing_inv_det M hM.isUnit_det)

private lemma inv_eq_of_mul_eq_one {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ}
    (h : M * N = 1) : M⁻¹ = N := by
  have hU := Matrix.isUnit_det_of_right_inverse h
  calc M⁻¹ = (M⁻¹ * M) * N := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
    _ = N := by rw [Matrix.nonsing_inv_mul M hU, Matrix.one_mul]

/-- The inverse of a product of unimodular matrices reverses the order of factors. -/
theorem IsUnimodularInt.mul_inv_rev {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) (hN : IsUnimodularInt N) : (M * N)⁻¹ = N⁻¹ * M⁻¹ :=
  inv_eq_of_mul_eq_one <| by
    rw [Matrix.mul_assoc M N, ← Matrix.mul_assoc N, hN.mul_inv_cancel, Matrix.one_mul,
      hM.mul_inv_cancel]

/-- The inverse of the inverse of a unimodular integer matrix is the original matrix. -/
theorem IsUnimodularInt.inv_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : M⁻¹⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M hM.isUnit_det

/-- A list product of unimodular integer matrices is unimodular. -/
theorem isUnimodularInt_list_prod {d : ℕ} {L : List (Matrix (Fin d) (Fin d) ℤ)}
    (hL : ∀ M ∈ L, IsUnimodularInt M) : IsUnimodularInt L.prod := by
  induction L with
  | nil => simp
  | cons M L ih =>
    rw [List.prod_cons]
    exact (hL M (List.mem_cons_self ..)).mul (ih fun N hN ↦ hL N (List.mem_cons_of_mem _ hN))

/-- A unimodular integer matrix maps `ℤ^d` onto `ℤ^d`. -/
theorem intLatticeSubgroup_eq_top_of_isUnimodularInt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsUnimodularInt M) : Matrix.intLatticeSubgroup M = ⊤ := by
  simpa using Matrix.intLatticeSubgroup_mul_of_isUnit_det
    (A := (1 : Matrix (Fin d) (Fin d) ℤ)) hM.isUnit_det

/-- Right multiplication by a unimodular integer matrix preserves `Matrix.intLatticeSubgroup`. -/
theorem intLatticeSubgroup_mul_of_isUnimodularInt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : IsUnimodularInt U) :
    Matrix.intLatticeSubgroup (A * U) = Matrix.intLatticeSubgroup A :=
  Matrix.intLatticeSubgroup_mul_of_isUnit_det hU.isUnit_det

/-- `B` is *integrally similar* to `C` by `S` if `S` is unimodular and `C = S * B * S⁻¹`. -/
def IntegrallySimilarBy {d : ℕ} (B C S : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  IsUnimodularInt S ∧ C = S * B * S⁻¹

/-- Definitional equation for `IntegrallySimilarBy`. -/
theorem integrallySimilarBy_def {d : ℕ} (B C S : Matrix (Fin d) (Fin d) ℤ) :
    IntegrallySimilarBy B C S = (IsUnimodularInt S ∧ C = S * B * S⁻¹) := rfl

/-- Characterization of `IntegrallySimilarBy`. -/
@[simp, grind =] theorem integrallySimilarBy_iff {d : ℕ} {B C S : Matrix (Fin d) (Fin d) ℤ} :
    IntegrallySimilarBy B C S ↔ IsUnimodularInt S ∧ C = S * B * S⁻¹ := Iff.rfl

/-- When `S` is unimodular, `IntegrallySimilarBy B C S` is equivalent to `C * S = S * B`. -/
theorem integrallySimilarBy_iff_mul_eq {d : ℕ} {B C S : Matrix (Fin d) (Fin d) ℤ}
    (hS : IsUnimodularInt S) : IntegrallySimilarBy B C S ↔ C * S = S * B := by
  rw [integrallySimilarBy_iff, and_iff_right hS]
  exact ⟨fun h ↦ by rw [h, Matrix.mul_assoc, hS.inv_mul_cancel, Matrix.mul_one],
    fun h ↦ by rw [← Matrix.mul_one C, ← hS.mul_inv_cancel, ← Matrix.mul_assoc, h]⟩

/-- Recovering `B` from `IntegrallySimilarBy B C S` as `S⁻¹ * C * S`. -/
theorem IntegrallySimilarBy.eq_inv_mul_mul {d : ℕ} {B C S : Matrix (Fin d) (Fin d) ℤ}
    (h : IntegrallySimilarBy B C S) : B = S⁻¹ * C * S := by
  have hmul : C * S = S * B := (integrallySimilarBy_iff_mul_eq h.1).mp h
  rw [← Matrix.one_mul B, ← h.1.inv_mul_cancel, Matrix.mul_assoc, ← hmul, Matrix.mul_assoc]

/-- Integrally similar matrices have the same determinant. -/
theorem IntegrallySimilarBy.det_eq {d : ℕ} {B C S : Matrix (Fin d) (Fin d) ℤ}
    (h : IntegrallySimilarBy B C S) : C.det = B.det := by
  have hmul : C * S = S * B := (integrallySimilarBy_iff_mul_eq h.1).mp h
  have hdet : C.det * S.det = S.det * B.det := by rw [← Matrix.det_mul, hmul, Matrix.det_mul]
  exact mul_right_cancel₀ h.1.det_ne_zero (hdet.trans (mul_comm S.det B.det))

/-- Integrally similar matrices have the same determinant absolute value. -/
theorem IntegrallySimilarBy.natAbs_det_eq {d : ℕ} {B C S : Matrix (Fin d) (Fin d) ℤ}
    (h : IntegrallySimilarBy B C S) : C.det.natAbs = B.det.natAbs :=
  congrArg Int.natAbs h.det_eq

/-- Reflexivity of `IntegrallySimilarBy` via `1`. -/
theorem integrallySimilarBy_refl {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    IntegrallySimilarBy B B 1 := ⟨isUnimodularInt_one, by simp⟩

/-- Symmetry of `IntegrallySimilarBy` via `S⁻¹`. -/
theorem IntegrallySimilarBy.symm {d : ℕ} {B C S : Matrix (Fin d) (Fin d) ℤ}
    (h : IntegrallySimilarBy B C S) : IntegrallySimilarBy C B S⁻¹ :=
  ⟨h.1.inv, by rw [h.1.inv_inv, h.eq_inv_mul_mul]⟩

/-- Transitivity of `IntegrallySimilarBy` via `S₂ * S₁`. -/
theorem IntegrallySimilarBy.trans {d : ℕ} {B C D S₁ S₂ : Matrix (Fin d) (Fin d) ℤ}
    (h₁ : IntegrallySimilarBy B C S₁) (h₂ : IntegrallySimilarBy C D S₂) :
    IntegrallySimilarBy B D (S₂ * S₁) :=
  ⟨h₂.1.mul h₁.1, by rw [h₂.1.mul_inv_rev h₁.1, h₂.2, h₁.2]; simp [Matrix.mul_assoc]⟩

/-- Two square integer matrices `B` and `C` are *integrally similar* if there exists a unimodular
integer matrix `S` with `C = S * B * S⁻¹`. -/
def IntegrallySimilar {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∃ S : Matrix (Fin d) (Fin d) ℤ, IntegrallySimilarBy B C S

/-- Definitional equation for `IntegrallySimilar`. -/
theorem integrallySimilar_def {d : ℕ} (B C : Matrix (Fin d) (Fin d) ℤ) :
    IntegrallySimilar B C = ∃ S : Matrix (Fin d) (Fin d) ℤ, IntegrallySimilarBy B C S := rfl

/-- Characterization of `IntegrallySimilar`. -/
@[simp, grind =] theorem integrallySimilar_iff {d : ℕ} {B C : Matrix (Fin d) (Fin d) ℤ} :
    IntegrallySimilar B C ↔ ∃ S : Matrix (Fin d) (Fin d) ℤ, IntegrallySimilarBy B C S := Iff.rfl

/-- `IntegrallySimilar` is reflexive. -/
theorem integrallySimilar_refl {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) : IntegrallySimilar B B :=
  ⟨1, integrallySimilarBy_refl B⟩

/-- `IntegrallySimilar` is symmetric. -/
theorem IntegrallySimilar.symm {d : ℕ} {B C : Matrix (Fin d) (Fin d) ℤ}
    (h : IntegrallySimilar B C) : IntegrallySimilar C B :=
  let ⟨S, hS⟩ := h; ⟨S⁻¹, hS.symm⟩

/-- `IntegrallySimilar` is transitive. -/
theorem IntegrallySimilar.trans {d : ℕ} {B C D : Matrix (Fin d) (Fin d) ℤ}
    (h₁ : IntegrallySimilar B C) (h₂ : IntegrallySimilar C D) : IntegrallySimilar B D :=
  let ⟨S₁, hS₁⟩ := h₁; let ⟨S₂, hS₂⟩ := h₂; ⟨S₂ * S₁, hS₁.trans hS₂⟩

end BasicDefs

/-! ### Elementary matrices and their algebraic rules -/

section ElementaryMatrices

/-- Matrix unit `Δ_{i j}` with `1` at `(i, j)` and `0` elsewhere. -/
def deltaMat {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℤ := Matrix.single i j 1

/-- Definitional equation for `deltaMat`. -/
theorem deltaMat_def {d : ℕ} (i j : Fin d) : deltaMat i j = Matrix.single i j 1 := rfl

/-- Entrywise evaluation of `deltaMat`. -/
@[simp, grind =] theorem deltaMat_apply {d : ℕ} (i j a b : Fin d) :
    deltaMat i j a b = if i = a ∧ j = b then 1 else 0 := Matrix.single_apply i j (1 : ℤ) a b

/-- Transpose of a matrix unit `deltaMat i j`. -/
@[simp] theorem deltaMat_transpose {d : ℕ} (i j : Fin d) : (deltaMat i j)ᵀ = deltaMat j i :=
  Matrix.transpose_single i j (1 : ℤ)

/-- Multiplication rule `Δ_{m n} * Δ_{k l} = δ_{n k} Δ_{m l}`. -/
theorem deltaMat_mul_deltaMat {d : ℕ} (m n k l : Fin d) :
    deltaMat m n * deltaMat k l = if n = k then deltaMat m l else 0 := by
  split_ifs with h
  · subst h; simp [deltaMat_def]
  · exact Matrix.single_mul_single_of_ne (1 : ℤ) m n k h 1

/-- Matrix-vector product `deltaMat i j *ᵥ v = v j • e_i`. -/
theorem deltaMat_mulVec {d : ℕ} (i j : Fin d) (v : Fin d → ℤ) :
    deltaMat i j *ᵥ v = v j • Pi.single i (1 : ℤ) := by
  simpa [deltaMat_def, mul_one] using Matrix.single_mulVec_eq i j (1 : ℤ) v

/-- Row-vector-matrix product `v ᵥ* deltaMat i j = v i • e_j`. -/
theorem vecMul_deltaMat {d : ℕ} (i j : Fin d) (v : Fin d → ℤ) :
    v ᵥ* deltaMat i j = v i • Pi.single j (1 : ℤ) := by
  rw [← Matrix.mulVec_transpose, deltaMat_transpose, deltaMat_mulVec]

/-- Column-swap matrix `I_{i j}` obtained by exchanging columns `i` and `j` of the identity. -/
def swapMat {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℤ :=
  (1 : Matrix (Fin d) (Fin d) ℤ).submatrix id (Equiv.swap i j)

/-- Definitional equation for `swapMat`. -/
theorem swapMat_def {d : ℕ} (i j : Fin d) :
    swapMat i j = (1 : Matrix (Fin d) (Fin d) ℤ).submatrix id (Equiv.swap i j) := rfl

/-- Entrywise evaluation of `swapMat`. -/
@[simp, grind =] theorem swapMat_apply {d : ℕ} (i j a b : Fin d) :
    swapMat i j a b = if a = Equiv.swap i j b then 1 else 0 := rfl

/-- Swapping an index with itself gives the identity matrix. -/
@[simp] theorem swapMat_self {d : ℕ} (i : Fin d) : swapMat i i = 1 := by
  ext a b; simp [Matrix.one_apply]

/-- Symmetry of `swapMat` in its two indices: `I_{i j} = I_{j i}`. -/
theorem swapMat_comm {d : ℕ} (i j : Fin d) : swapMat i j = swapMat j i := by
  ext a b; simp [Equiv.swap_comm]

/-- `swapMat i j` is symmetric under transpose. -/
@[simp] theorem swapMat_transpose {d : ℕ} (i j : Fin d) : (swapMat i j)ᵀ = swapMat i j := by
  ext a b; rw [transpose_apply, swapMat_apply, swapMat_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [h1, Equiv.swap_apply_self]) h2
  · exact absurd (by rw [h2, Equiv.swap_apply_self]) h1
  · rfl

/-- `swapMat i j` is an involution: `I_{i j} * I_{i j} = 1`. -/
@[simp] theorem swapMat_mul_swapMat {d : ℕ} (i j : Fin d) : swapMat i j * swapMat i j = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_eq_single (Equiv.swap i j a)]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, (Equiv.swap i j).injective.ne hab]
  · intro k hk; have hne : a ≠ Equiv.swap i j k := fun ha ↦ hk (by rw [ha, Equiv.swap_apply_self])
    simp [hne]

/-- Every `swapMat i j` is unimodular. -/
theorem isUnimodularInt_swapMat {d : ℕ} (i j : Fin d) : IsUnimodularInt (swapMat i j) := by
  rw [isUnimodularInt_iff]
  have hmul : (swapMat i j).det * (swapMat i j).det = 1 := by
    rw [← Matrix.det_mul, swapMat_mul_swapMat, Matrix.det_one]
  have hnat : (swapMat i j).det.natAbs * (swapMat i j).det.natAbs = 1 := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
  have hle : (swapMat i j).det.natAbs ≤ 1 := Nat.le_of_dvd zero_lt_one ⟨_, hnat.symm⟩
  have hne : (swapMat i j).det.natAbs ≠ 0 := fun h ↦ by simp [h] at hnat
  omega

/-- `swapMat i j` is its own inverse: `I_{i j}⁻¹ = I_{i j}`. -/
@[simp] theorem inv_swapMat {d : ℕ} (i j : Fin d) : (swapMat i j)⁻¹ = swapMat i j :=
  inv_eq_of_mul_eq_one (swapMat_mul_swapMat i j)

/-- Entrywise formula for right multiplication by `swapMat i j`. -/
theorem mul_swapMat_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (i j a b : Fin d) :
    (B * swapMat i j) a b = B a (Equiv.swap i j b) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Equiv.swap i j b)]
  · simp
  · intro k hk; simp [hk]

/-- Entrywise formula for left multiplication by `swapMat i j`. -/
theorem swapMat_mul_apply {d : ℕ} (i j : Fin d) (B : Matrix (Fin d) (Fin d) ℤ) (a b : Fin d) :
    (swapMat i j * B) a b = B (Equiv.swap i j a) b := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Equiv.swap i j a)]
  · simp
  · intro k hk; have hne : a ≠ Equiv.swap i j k := fun ha ↦ hk (by rw [ha, Equiv.swap_apply_self])
    simp [hne]

/-- Right multiplication by `swapMat i j` sends column `j` to column `i`. -/
theorem col_mul_swapMat_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (B * swapMat i j).col i = B.col j := by ext a; simp [Matrix.col, mul_swapMat_apply]

/-- Right multiplication by `swapMat i j` sends column `i` to column `j`. -/
theorem col_mul_swapMat_right {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (B * swapMat i j).col j = B.col i := by ext a; simp [Matrix.col, mul_swapMat_apply]

/-- Right multiplication by `swapMat i j` leaves columns distinct from `i` and `j` unchanged. -/
theorem col_mul_swapMat_ne {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) {i j k : Fin d}
    (hki : k ≠ i) (hkj : k ≠ j) : (B * swapMat i j).col k = B.col k := by
  ext a; simp [Matrix.col, mul_swapMat_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Multiplying a vector on the left by `swapMat i j` swaps coordinates `i` and `j`. -/
theorem swapMat_mulVec {d : ℕ} (i j : Fin d) (v : Fin d → ℤ) (a : Fin d) :
    (swapMat i j *ᵥ v) a = v (Equiv.swap i j a) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (Equiv.swap i j a)]
  · simp
  · intro k hk; have hne : a ≠ Equiv.swap i j k := fun ha ↦ hk (by rw [ha, Equiv.swap_apply_self])
    simp [hne]

/-- Conjugating a matrix unit `deltaMat a b` by `swapMat p q` permutes both indices. -/
theorem swapMat_mul_deltaMat_mul_swapMat {d : ℕ} (p q a b : Fin d) :
    swapMat p q * deltaMat a b * swapMat p q =
      deltaMat (Equiv.swap p q a) (Equiv.swap p q b) := by
  ext x y
  rw [mul_swapMat_apply, swapMat_mul_apply, deltaMat_apply, deltaMat_apply]
  have hx : Equiv.swap p q a = x ↔ a = Equiv.swap p q x :=
    ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
  have hy : Equiv.swap p q b = y ↔ b = Equiv.swap p q y :=
    ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
  simp only [hx, hy]

/-- Sign-change matrix `S_p = I - 2 Δ_{p p}`. -/
def signMat {d : ℕ} (p : Fin d) : Matrix (Fin d) (Fin d) ℤ := 1 - (2 : ℤ) • deltaMat p p

/-- Definitional equation for `signMat`. -/
theorem signMat_def {d : ℕ} (p : Fin d) : signMat p = 1 - (2 : ℤ) • deltaMat p p := rfl

/-- Entrywise evaluation of `signMat`. -/
@[simp, grind =] theorem signMat_apply {d : ℕ} (p a b : Fin d) :
    signMat p a b = if a = b then (if a = p then -1 else 1) else 0 := by
  rw [signMat_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    deltaMat_apply]
  by_cases hab : a = b
  · subst hab; by_cases hap : p = a <;> simp [hap, eq_comm]
  · by_cases hap : p = a
    · subst hap; simp [hab]
    · simp [hab, hap]

/-- `signMat p` is symmetric under transpose. -/
@[simp] theorem signMat_transpose {d : ℕ} (p : Fin d) : (signMat p)ᵀ = signMat p := by
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- `signMat p` is an involution: `S_p * S_p = 1`. -/
@[simp] theorem signMat_mul_signMat {d : ℕ} (p : Fin d) : signMat p * signMat p = 1 := by
  ext a b; rw [Matrix.mul_apply, Fintype.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; by_cases hap : a = p <;> simp [hap]
    · simp [hab]
  · intro k hk; simp [hk.symm]

/-- `signMat p` has determinant `-1`. -/
theorem det_signMat {d : ℕ} (p : Fin d) : (signMat p).det = -1 := by
  have hdiag : signMat p = Matrix.diagonal fun i : Fin d ↦ if i = p then (-1 : ℤ) else 1 := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_eq_single p]
  · simp
  · intro i hi; simp [hi]

/-- Every `signMat p` is unimodular. -/
theorem isUnimodularInt_signMat {d : ℕ} (p : Fin d) : IsUnimodularInt (signMat p) := by
  rw [isUnimodularInt_iff, det_signMat]; rfl

/-- `signMat p` is its own inverse: `S_p⁻¹ = S_p`. -/
@[simp] theorem inv_signMat {d : ℕ} (p : Fin d) : (signMat p)⁻¹ = signMat p :=
  inv_eq_of_mul_eq_one (signMat_mul_signMat p)

/-- Right multiplication by `signMat p` negates column `p`. -/
theorem col_mul_signMat_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (p : Fin d) :
    (B * signMat p).col p = -B.col p := by
  ext a; rw [Matrix.col_apply, Pi.neg_apply, Matrix.col_apply, Matrix.mul_apply,
    Fintype.sum_eq_single p]
  · simp
  · intro k hk; simp [hk]

/-- Right multiplication by `signMat p` leaves columns other than `p` unchanged. -/
theorem col_mul_signMat_ne {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) {p k : Fin d} (hk : k ≠ p) :
    (B * signMat p).col k = B.col k := by
  ext a; rw [Matrix.col_apply, Matrix.col_apply, Matrix.mul_apply, Fintype.sum_eq_single k]
  · simp [hk]
  · intro j hj; simp [hj]

/-- Doubling matrix `D_p = I + Δ_{p p}`. -/
def doubleMat {d : ℕ} (p : Fin d) : Matrix (Fin d) (Fin d) ℤ := 1 + deltaMat p p

/-- Definitional equation for `doubleMat`. -/
theorem doubleMat_def {d : ℕ} (p : Fin d) : doubleMat p = 1 + deltaMat p p := rfl

/-- Entrywise evaluation of `doubleMat`. -/
@[simp, grind =] theorem doubleMat_apply {d : ℕ} (p a b : Fin d) :
    doubleMat p a b = if a = b then (if a = p then 2 else 1) else 0 := by
  rw [doubleMat_def, Matrix.add_apply, Matrix.one_apply, deltaMat_apply]
  by_cases hab : a = b
  · subst hab; by_cases hap : p = a <;> simp [hap, eq_comm]
  · by_cases hap : p = a
    · subst hap; simp [hab]
    · simp [hab, hap]

/-- `doubleMat p` is symmetric under transpose. -/
@[simp] theorem doubleMat_transpose {d : ℕ} (p : Fin d) : (doubleMat p)ᵀ = doubleMat p := by
  ext a b; by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- `doubleMat p` has determinant `2`. -/
theorem det_doubleMat {d : ℕ} (p : Fin d) : (doubleMat p).det = 2 := by
  have hdiag : doubleMat p = Matrix.diagonal fun i : Fin d ↦ if i = p then (2 : ℤ) else 1 := by
    ext a b; simp [Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_eq_single p]
  · simp
  · intro i hi; simp [hi]

/-- Action of `doubleMat p` on a vector multiplies coordinate `p` by `2`. -/
theorem doubleMat_mulVec {d : ℕ} (p : Fin d) (v : Fin d → ℤ) (a : Fin d) :
    (doubleMat p *ᵥ v) a = if a = p then 2 * v p else v a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single a]
  · simp [doubleMat_apply]; split_ifs with h <;> simp [h]
  · intro j hj; simp [hj.symm]

/-- Right multiplication by `doubleMat p` multiplies column `p` by `2`. -/
theorem col_mul_doubleMat_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (p : Fin d) :
    (B * doubleMat p).col p = (2 : ℤ) • B.col p := by
  ext a; rw [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.mul_apply,
    Fintype.sum_eq_single p]
  · simp [mul_comm]
  · intro j hj; simp [hj]

/-- Right multiplication by `doubleMat p` leaves columns other than `p` unchanged. -/
theorem col_mul_doubleMat_ne {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) {p k : Fin d} (hk : k ≠ p) :
    (B * doubleMat p).col k = B.col k := by
  ext a; rw [Matrix.col_apply, Matrix.col_apply, Matrix.mul_apply, Fintype.sum_eq_single k]
  · simp [hk]
  · intro j hj; simp [hj]

/-- Right multiplication of a matrix unit by `doubleMat p`. -/
theorem deltaMat_mul_doubleMat {d : ℕ} (i j p : Fin d) :
    deltaMat i j * doubleMat p = if j = p then (2 : ℤ) • deltaMat i j else deltaMat i j := by
  rw [doubleMat_def, Matrix.mul_add, Matrix.mul_one, deltaMat_mul_deltaMat]
  split_ifs with h
  · subst h; rw [two_smul]
  · rw [add_zero]

/-- Conjugating `doubleMat p` by `swapMat p q` yields `doubleMat q`. -/
theorem swapMat_mul_doubleMat_mul_swapMat {d : ℕ} (p q : Fin d) :
    swapMat p q * doubleMat p * swapMat p q = doubleMat q := by
  rw [doubleMat_def, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    swapMat_mul_swapMat, swapMat_mul_deltaMat_mul_swapMat, Equiv.swap_apply_left, doubleMat_def]

/-- Real inverse formula `D_p⁻¹ = I - (1 / 2) Δ_{p p}` over `ℝ`. -/
theorem inv_doubleMat_real {d : ℕ} (p : Fin d) :
    ((doubleMat p).map (Int.castRingHom ℝ))⁻¹ =
      1 - (1 / 2 : ℝ) • (deltaMat p p).map (Int.castRingHom ℝ) := by
  let D : Matrix (Fin d) (Fin d) ℝ := (doubleMat p).map (Int.castRingHom ℝ)
  let N : Matrix (Fin d) (Fin d) ℝ := 1 - (1 / 2 : ℝ) • (deltaMat p p).map (Int.castRingHom ℝ)
  have hdet : IsUnit D.det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ) (doubleMat p)
    rw [RingHom.mapMatrix_apply] at hmap
    have hd : D.det = 2 := by rw [← hmap, det_doubleMat]; norm_num
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hDN : D * N = 1 := by
    have hdelta2 : (deltaMat p p).map (Int.castRingHom ℝ) *
        (deltaMat p p).map (Int.castRingHom ℝ) = (deltaMat p p).map (Int.castRingHom ℝ) := by
      rw [← Matrix.map_mul (f := Int.castRingHom ℝ), deltaMat_mul_deltaMat]; simp
    have hD : D = 1 + (deltaMat p p).map (Int.castRingHom ℝ) := by
      ext a b
      dsimp only [D]
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, doubleMat_apply,
        deltaMat_apply, Int.coe_castRingHom]
      by_cases hab : a = b
      · subst hab; by_cases hap : p = a
        · subst hap; norm_num
        · simp [hap, Ne.symm hap]
      · by_cases hap : p = a
        · subst hap; simp [hab]
        · simp [hab, hap]
    dsimp only [N]
    rw [hD]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, hdelta2]
    ext a b; simp [Matrix.one_apply]; split_ifs <;> norm_num
  calc D⁻¹ = (D⁻¹ * D) * N := by rw [Matrix.mul_assoc, hDN, Matrix.mul_one]
    _ = N := by rw [Matrix.nonsing_inv_mul D hdet, Matrix.one_mul]

/-- `doubleMat p` has no integer matrix inverse (`D_p⁻¹ ∉ 𝔐`). -/
theorem not_exists_doubleMat_mul_eq_one {d : ℕ} (p : Fin d) :
    ¬ ∃ N : Matrix (Fin d) (Fin d) ℤ, doubleMat p * N = 1 := by
  rintro ⟨N, hN⟩
  have hdet : (doubleMat p).det * N.det = 1 := by rw [← Matrix.det_mul, hN, Matrix.det_one]
  rw [det_doubleMat] at hdet; omega

/-- Multiplication rule `(1 + a • Δ_{i j}) * (1 + b • Δ_{i j}) = 1 + (a + b) • Δ_{i j}` for
`i ≠ j`. -/
theorem one_add_zsmul_deltaMat_mul {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a b : ℤ) :
    (1 + a • deltaMat i j) * (1 + b • deltaMat i j) = 1 + (a + b) • deltaMat i j := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, deltaMat_mul_deltaMat, hij.symm, ↓reduceIte,
    smul_zero, add_zero, add_assoc, ← add_smul]

/-- `(1 + Δ_{i j}) * (1 - Δ_{i j}) = 1` for `i ≠ j`. -/
theorem one_add_deltaMat_mul_one_sub_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (1 + deltaMat i j) * (1 - deltaMat i j) = 1 := by
  simpa [sub_eq_add_neg] using one_add_zsmul_deltaMat_mul hij 1 (-1)

/-- `(1 - Δ_{i j}) * (1 + Δ_{i j}) = 1` for `i ≠ j`. -/
theorem one_sub_deltaMat_mul_one_add_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (1 - deltaMat i j) * (1 + deltaMat i j) = 1 := by
  simpa [sub_eq_add_neg] using one_add_zsmul_deltaMat_mul hij (-1) 1

/-- For `i ≠ j` and `a : ℤ`, `1 + a • deltaMat i j` is unimodular. -/
theorem isUnimodularInt_one_add_zsmul_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a : ℤ) :
    IsUnimodularInt (1 + a • deltaMat i j) :=
  isUnimodularInt_iff_isUnit_det.mpr <|
    Matrix.isUnit_det_of_right_inverse (B := 1 + (-a) • deltaMat i j) <| by
      rw [one_add_zsmul_deltaMat_mul hij, add_neg_cancel, zero_smul, add_zero]

/-- For `i ≠ j`, `1 + deltaMat i j` is unimodular. -/
theorem isUnimodularInt_one_add_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    IsUnimodularInt (1 + deltaMat i j) := by
  simpa using isUnimodularInt_one_add_zsmul_deltaMat hij 1

/-- For `i ≠ j`, `1 - deltaMat i j` is unimodular. -/
theorem isUnimodularInt_one_sub_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    IsUnimodularInt (1 - deltaMat i j) := by
  simpa [sub_eq_add_neg] using isUnimodularInt_one_add_zsmul_deltaMat hij (-1)

/-- Inverse formula `(1 + a • Δ_{i j})⁻¹ = 1 - a • Δ_{i j}` for `i ≠ j`. -/
theorem inv_one_add_zsmul_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) (a : ℤ) :
    (1 + a • deltaMat i j)⁻¹ = 1 - a • deltaMat i j :=
  inv_eq_of_mul_eq_one <| by simpa [sub_eq_add_neg] using one_add_zsmul_deltaMat_mul hij a (-a)

/-- Inverse formula `(1 + Δ_{i j})⁻¹ = 1 - Δ_{i j}` for `i ≠ j`. -/
theorem inv_one_add_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (1 + deltaMat i j)⁻¹ = 1 - deltaMat i j := by simpa using inv_one_add_zsmul_deltaMat hij 1

/-- Inverse formula `(1 - Δ_{i j})⁻¹ = 1 + Δ_{i j}` for `i ≠ j`. -/
theorem inv_one_sub_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (1 - deltaMat i j)⁻¹ = 1 + deltaMat i j := by
  simpa [sub_eq_add_neg] using inv_one_add_zsmul_deltaMat hij (-1)

/-- Right multiplication by `1 + c • Δ_{i j}` adds `c` times column `i` to column `j`. -/
theorem col_mul_one_add_zsmul_deltaMat_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (i j : Fin d) (c : ℤ) :
    (B * (1 + c • deltaMat i j)).col j = B.col j + c • B.col i := by
  ext a
  rw [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
    Matrix.col_apply, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_eq_single i]
  · simp
  · intro k hk; simp [hk.symm]

/-- Right multiplication by `1 + c • Δ_{i j}` leaves columns other than `j` unchanged. -/
theorem col_mul_one_add_zsmul_deltaMat_ne {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin d) {j k : Fin d} (hk : k ≠ j) (c : ℤ) :
    (B * (1 + c • deltaMat i j)).col k = B.col k := by
  ext a
  rw [Matrix.col_apply, Matrix.col_apply, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  simp [hk.symm]

/-- Right multiplication by `1 + Δ_{i j}` adds column `i` to column `j`. -/
theorem col_mul_one_add_deltaMat_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (B * (1 + deltaMat i j)).col j = B.col j + B.col i := by
  simpa using col_mul_one_add_zsmul_deltaMat_eq B i j 1

/-- Right multiplication by `1 + Δ_{i j}` leaves columns other than `j` unchanged. -/
theorem col_mul_one_add_deltaMat_ne {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin d) {j k : Fin d} (hk : k ≠ j) : (B * (1 + deltaMat i j)).col k = B.col k := by
  simpa using col_mul_one_add_zsmul_deltaMat_ne B i hk 1

/-- Right multiplication by `1 - Δ_{i j}` subtracts column `i` from column `j`. -/
theorem col_mul_one_sub_deltaMat_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    (B * (1 - deltaMat i j)).col j = B.col j - B.col i := by
  simpa [sub_eq_add_neg] using col_mul_one_add_zsmul_deltaMat_eq B i j (-1)

/-- Right multiplication by `1 - Δ_{i j}` leaves columns other than `j` unchanged. -/
theorem col_mul_one_sub_deltaMat_ne {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin d) {j k : Fin d} (hk : k ≠ j) : (B * (1 - deltaMat i j)).col k = B.col k := by
  simpa [sub_eq_add_neg] using col_mul_one_add_zsmul_deltaMat_ne B i hk (-1)

/-- The set `𝔊` of elementary `d × d` integral matrices: sign changes `S_p`, elementary shears
`1 ± Δ_{i j}` (`i ≠ j`), and column swaps `I_{i j}`. -/
def elemGenSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℤ) :=
  {M | (∃ p : Fin d, M = signMat p) ∨ (∃ i j : Fin d, i ≠ j ∧ M = 1 + deltaMat i j) ∨
    (∃ i j : Fin d, i ≠ j ∧ M = 1 - deltaMat i j) ∨ (∃ i j : Fin d, M = swapMat i j)}

/-- Definitional equation for `elemGenSet`. -/
theorem elemGenSet_def (d : ℕ) :
    elemGenSet d = {M | (∃ p : Fin d, M = signMat p) ∨
      (∃ i j : Fin d, i ≠ j ∧ M = 1 + deltaMat i j) ∨
      (∃ i j : Fin d, i ≠ j ∧ M = 1 - deltaMat i j) ∨ (∃ i j : Fin d, M = swapMat i j)} := rfl

/-- Membership characterization for `elemGenSet`. -/
@[simp, grind =] theorem mem_elemGenSet_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} :
    M ∈ elemGenSet d ↔ (∃ p : Fin d, M = signMat p) ∨
      (∃ i j : Fin d, i ≠ j ∧ M = 1 + deltaMat i j) ∨
      (∃ i j : Fin d, i ≠ j ∧ M = 1 - deltaMat i j) ∨ (∃ i j : Fin d, M = swapMat i j) := Iff.rfl

/-- `signMat p` belongs to `elemGenSet d`. -/
theorem signMat_mem_elemGenSet {d : ℕ} (p : Fin d) : signMat p ∈ elemGenSet d := Or.inl ⟨p, rfl⟩

/-- `1 + deltaMat i j` belongs to `elemGenSet d` whenever `i ≠ j`. -/
theorem one_add_deltaMat_mem_elemGenSet {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    1 + deltaMat i j ∈ elemGenSet d := Or.inr (Or.inl ⟨i, j, hij, rfl⟩)

/-- `1 - deltaMat i j` belongs to `elemGenSet d` whenever `i ≠ j`. -/
theorem one_sub_deltaMat_mem_elemGenSet {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    1 - deltaMat i j ∈ elemGenSet d := Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))

/-- `swapMat i j` belongs to `elemGenSet d`. -/
theorem swapMat_mem_elemGenSet {d : ℕ} (i j : Fin d) : swapMat i j ∈ elemGenSet d :=
  Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))

/-- Every elementary generator is unimodular (`𝔊 ⊂ 𝔐`). -/
theorem elemGenSet_subset_unimodular {d : ℕ} : ∀ M ∈ elemGenSet d, IsUnimodularInt M := by
  rintro M (⟨p, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩)
  · exact isUnimodularInt_signMat p
  · exact isUnimodularInt_one_add_deltaMat hij
  · exact isUnimodularInt_one_sub_deltaMat hij
  · exact isUnimodularInt_swapMat i j

/-- `elemGenSet d` is closed under nonsingular matrix inversion. -/
theorem inv_mem_elemGenSet_of_mem {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : M ∈ elemGenSet d) : M⁻¹ ∈ elemGenSet d := by
  rcases mem_elemGenSet_iff.mp hM with
    ⟨p, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩
  · rw [inv_signMat]; exact signMat_mem_elemGenSet p
  · rw [inv_one_add_deltaMat hij]; exact one_sub_deltaMat_mem_elemGenSet hij
  · rw [inv_one_sub_deltaMat hij]; exact one_add_deltaMat_mem_elemGenSet hij
  · rw [inv_swapMat]; exact swapMat_mem_elemGenSet i j

/-- `elemGenSet d` is closed under matrix transpose. -/
theorem transpose_mem_elemGenSet_of_mem {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : M ∈ elemGenSet d) : Mᵀ ∈ elemGenSet d := by
  rcases mem_elemGenSet_iff.mp hM with
    ⟨p, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩
  · rw [signMat_transpose]; exact signMat_mem_elemGenSet p
  · rw [Matrix.transpose_add, Matrix.transpose_one, deltaMat_transpose]
    exact one_add_deltaMat_mem_elemGenSet hij.symm
  · rw [Matrix.transpose_sub, Matrix.transpose_one, deltaMat_transpose]
    exact one_sub_deltaMat_mem_elemGenSet hij.symm
  · rw [swapMat_transpose]; exact swapMat_mem_elemGenSet i j

/-- Predicate asserting that `M` is a finite product of matrices from `elemGenSet d`. -/
def IsElemGenProd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  ∃ L : List (Matrix (Fin d) (Fin d) ℤ), (∀ G ∈ L, G ∈ elemGenSet d) ∧ L.prod = M

/-- Definitional equation for `IsElemGenProd`. -/
theorem isElemGenProd_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    IsElemGenProd M =
      ∃ L : List (Matrix (Fin d) (Fin d) ℤ), (∀ G ∈ L, G ∈ elemGenSet d) ∧ L.prod = M := rfl

/-- Characterization of `IsElemGenProd`. -/
@[simp, grind =] theorem isElemGenProd_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} :
    IsElemGenProd M ↔
      ∃ L : List (Matrix (Fin d) (Fin d) ℤ), (∀ G ∈ L, G ∈ elemGenSet d) ∧ L.prod = M := Iff.rfl

/-- The identity matrix is a product of elementary generators (the empty product). -/
theorem isElemGenProd_one {d : ℕ} : IsElemGenProd (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), List.prod_nil⟩

/-- Every single elementary generator is an elementary generator product. -/
theorem isElemGenProd_of_mem_elemGenSet {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ}
    (hG : G ∈ elemGenSet d) : IsElemGenProd G :=
  ⟨[G], fun _ h ↦ (List.mem_singleton.mp h) ▸ hG, List.prod_singleton⟩

/-- Products of elementary generator products are elementary generator products. -/
theorem IsElemGenProd.mul {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsElemGenProd M) (hN : IsElemGenProd N) : IsElemGenProd (M * N) := by
  rcases hM with ⟨L₁, hL₁, rfl⟩; rcases hN with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₁ ++ L₂, fun G hG ↦ ?_, List.prod_append⟩
  rcases List.mem_append.mp hG with h1 | h2
  · exact hL₁ G h1
  · exact hL₂ G h2

/-- Every elementary generator product is unimodular. -/
theorem IsElemGenProd.isUnimodularInt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsElemGenProd M) : IsUnimodularInt M := by
  rcases hM with ⟨L, hL, rfl⟩
  exact isUnimodularInt_list_prod fun G hG ↦ elemGenSet_subset_unimodular G (hL G hG)

/-- Nonsingular inverses of elementary generator products are elementary generator products. -/
theorem IsElemGenProd.inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsElemGenProd M) : IsElemGenProd M⁻¹ := by
  rcases hM with ⟨L, hL, rfl⟩
  induction L with
  | nil => rw [List.prod_nil, inv_one]; exact isElemGenProd_one
  | cons G L ih =>
    rw [List.prod_cons]
    have hG : IsUnimodularInt G := elemGenSet_subset_unimodular G (hL G (List.mem_cons_self ..))
    have hLp : IsUnimodularInt L.prod := isUnimodularInt_list_prod fun X hX ↦
      elemGenSet_subset_unimodular X (hL X (List.mem_cons_of_mem _ hX))
    rw [hG.mul_inv_rev hLp]
    exact (ih fun X hX ↦ hL X (List.mem_cons_of_mem _ hX)).mul
      (isElemGenProd_of_mem_elemGenSet (inv_mem_elemGenSet_of_mem (hL G (List.mem_cons_self ..))))

/-- Transposes of elementary generator products are elementary generator products. -/
theorem IsElemGenProd.transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsElemGenProd M) : IsElemGenProd Mᵀ := by
  rcases hM with ⟨L, hL, rfl⟩
  induction L with
  | nil => rw [List.prod_nil, Matrix.transpose_one]; exact isElemGenProd_one
  | cons G L ih =>
    rw [List.prod_cons, Matrix.transpose_mul]
    exact (ih fun X hX ↦ hL X (List.mem_cons_of_mem _ hX)).mul
      (isElemGenProd_of_mem_elemGenSet
        (transpose_mem_elemGenSet_of_mem (hL G (List.mem_cons_self ..))))

/-- For `i ≠ j` and any `c : ℤ`, `1 + c • deltaMat i j` is an elementary generator product. -/
theorem isElemGenProd_one_add_zsmul_deltaMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) (c : ℤ) :
    IsElemGenProd (1 + c • deltaMat i j) := by
  induction c using Int.induction_on with
  | zero => simpa using isElemGenProd_one
  | succ n ih =>
    rw [← one_add_zsmul_deltaMat_mul hij (n : ℤ) 1, one_smul]
    exact ih.mul (isElemGenProd_of_mem_elemGenSet (one_add_deltaMat_mem_elemGenSet hij))
  | pred n ih =>
    rw [sub_eq_add_neg, ← one_add_zsmul_deltaMat_mul hij (-n : ℤ) (-1), neg_one_smul,
      ← sub_eq_add_neg]
    exact ih.mul (isElemGenProd_of_mem_elemGenSet (one_sub_deltaMat_mem_elemGenSet hij))

end ElementaryMatrices

/-! ### Positive lower-triangular factorization and generator theorem -/

section TriangularFactorization

/-- A square integer matrix `L` is *positive lower triangular* if all entries strictly above the
diagonal vanish (`i < j → L i j = 0`) and all diagonal entries are strictly positive
(`0 < L i i`). -/
def IsPosLowerTriangular {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  (∀ i j : Fin d, i < j → L i j = 0) ∧ (∀ i : Fin d, 0 < L i i)

/-- Definitional equation for `IsPosLowerTriangular`. -/
theorem isPosLowerTriangular_def {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ) :
    IsPosLowerTriangular L =
      ((∀ i j : Fin d, i < j → L i j = 0) ∧ (∀ i : Fin d, 0 < L i i)) := rfl

/-- Characterization of `IsPosLowerTriangular`. -/
@[simp, grind =] theorem isPosLowerTriangular_iff {d : ℕ} {L : Matrix (Fin d) (Fin d) ℤ} :
    IsPosLowerTriangular L ↔
      (∀ i j : Fin d, i < j → L i j = 0) ∧ (∀ i : Fin d, 0 < L i i) := Iff.rfl

/-- A positive lower-triangular matrix is lower triangular in Mathlib's sense. -/
theorem IsPosLowerTriangular.isLowerTriangular {d : ℕ} {L : Matrix (Fin d) (Fin d) ℤ}
    (hL : IsPosLowerTriangular L) : L.IsLowerTriangular := fun _ _ hij ↦ hL.1 _ _ hij

/-- The determinant of a positive lower-triangular matrix is the product of its diagonal
entries. -/
theorem IsPosLowerTriangular.det_eq_prod {d : ℕ} {L : Matrix (Fin d) (Fin d) ℤ}
    (hL : IsPosLowerTriangular L) : L.det = ∏ i : Fin d, L i i :=
  Matrix.det_of_isLowerTriangular L hL.isLowerTriangular

/-- Every positive lower-triangular matrix has strictly positive determinant. -/
theorem IsPosLowerTriangular.det_pos {d : ℕ} {L : Matrix (Fin d) (Fin d) ℤ}
    (hL : IsPosLowerTriangular L) : 0 < L.det := by
  rw [hL.det_eq_prod]; exact Finset.prod_pos fun i _ ↦ hL.2 i

private def liftSucc {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of (Fin.cases (Fin.cases 1 0) fun i ↦ Fin.cases 0 (M i))

@[simp] private lemma liftSucc_zero_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    liftSucc M 0 0 = 1 := rfl
@[simp] private lemma liftSucc_zero_succ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) :
    liftSucc M 0 j.succ = 0 := rfl
@[simp] private lemma liftSucc_succ_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (i : Fin d) :
    liftSucc M i.succ 0 = 0 := rfl
@[simp] private lemma liftSucc_succ_succ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) :
    liftSucc M i.succ j.succ = M i j := rfl

private lemma liftSucc_one {d : ℕ} : liftSucc (1 : Matrix (Fin d) (Fin d) ℤ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.one_apply, Fin.ext_iff]

private lemma liftSucc_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℤ) :
    liftSucc (M * N) = liftSucc M * liftSucc N := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

private lemma isElemGenProd_liftSucc {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (hM : IsElemGenProd M) : IsElemGenProd (liftSucc M) := by
  rcases hM with ⟨L, hL, rfl⟩
  induction L with
  | nil => rw [List.prod_nil, liftSucc_one]; exact isElemGenProd_one
  | cons G L ih =>
    rw [List.prod_cons, liftSucc_mul]
    refine IsElemGenProd.mul ?_ (ih fun X hX ↦ hL X (List.mem_cons_of_mem _ hX))
    rcases mem_elemGenSet_iff.mp (hL G (List.mem_cons_self ..)) with
      ⟨p, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩
    · rw [show liftSucc (signMat p) = signMat p.succ by
        ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;> simp [Fin.ext_iff]]
      exact isElemGenProd_of_mem_elemGenSet (signMat_mem_elemGenSet p.succ)
    · rw [show liftSucc (1 + deltaMat i j) = 1 + deltaMat i.succ j.succ by
        ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;>
          simp [Matrix.one_apply, Fin.ext_iff]]
      exact isElemGenProd_of_mem_elemGenSet
        (one_add_deltaMat_mem_elemGenSet fun h ↦ hij (Fin.succ_inj.mp h))
    · rw [show liftSucc (1 - deltaMat i j) = 1 - deltaMat i.succ j.succ by
        ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;>
          simp [Matrix.one_apply, Fin.ext_iff]]
      exact isElemGenProd_of_mem_elemGenSet
        (one_sub_deltaMat_mem_elemGenSet fun h ↦ hij (Fin.succ_inj.mp h))
    · have hswap0 : Equiv.swap i.succ j.succ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
      have hswap_succ (x : Fin d) : Equiv.swap i.succ j.succ x.succ = (Equiv.swap i j x).succ := by
        by_cases hx1 : x = i
        · subst hx1; simp
        · by_cases hx2 : x = j
          · subst hx2; simp
          · have h1 : x.succ ≠ i.succ := fun h ↦ hx1 (Fin.succ_inj.mp h)
            have h2 : x.succ ≠ j.succ := fun h ↦ hx2 (Fin.succ_inj.mp h)
            simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [show liftSucc (swapMat i j) = swapMat i.succ j.succ by
        ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;>
          simp [hswap0, hswap_succ, Fin.ext_iff]]
      exact isElemGenProd_of_mem_elemGenSet (swapMat_mem_elemGenSet i.succ j.succ)

private lemma exists_row_zero_nonneg_of_prefix {d : ℕ} (k : ℕ) (hk : k ≤ d + 1)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) :
    ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
      IsElemGenProd U ∧ ∀ j : Fin (d + 1), (j : ℕ) < k → 0 ≤ (M * U) 0 j := by
  induction k generalizing M with
  | zero => exact ⟨1, isElemGenProd_one, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨U₁, hU₁, hnonneg⟩ := ih (Nat.le_of_succ_le hk) M
    let j₀ : Fin (d + 1) := ⟨k, hk⟩
    by_cases hsign : 0 ≤ (M * U₁) 0 j₀
    · refine ⟨U₁, hU₁, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hnonneg j hlt
      · exact (Fin.ext heq : j = j₀) ▸ hsign
    · refine ⟨U₁ * signMat j₀,
        hU₁.mul (isElemGenProd_of_mem_elemGenSet (signMat_mem_elemGenSet j₀)), fun j hj ↦ ?_⟩
      rw [← Matrix.mul_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hlt
        have hcol := congrFun (col_mul_signMat_ne (M * U₁) hne) 0
        simp only [Matrix.col_apply] at hcol
        rw [hcol]; exact hnonneg j hlt
      · rw [(Fin.ext heq : j = j₀)]
        have hcol := congrFun (col_mul_signMat_eq (M * U₁) j₀) 0
        simp only [Matrix.col_apply, Pi.neg_apply] at hcol
        rw [hcol]; omega

private lemma exists_row_zero_pivot_of_nonneg {d : ℕ} :
    ∀ (s : ℕ) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ),
      M.det ≠ 0 → (∀ j : Fin (d + 1), 0 ≤ M 0 j) →
      (∑ j : Fin (d + 1), (M 0 j).natAbs) = s →
      ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
        IsElemGenProd U ∧ 0 < (M * U) 0 0 ∧ ∀ j : Fin d, (M * U) 0 j.succ = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro M hdet hnonneg hs
    by_cases htwo : ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ 0 < M 0 j₁ ∧ 0 < M 0 j₂
    · rcases htwo with ⟨j₁, j₂, hne, h1, h2⟩
      have hstep : ∀ a b : Fin (d + 1), a ≠ b → 0 < M 0 a → M 0 a ≤ M 0 b →
          ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
            IsElemGenProd U ∧ 0 < (M * U) 0 0 ∧ ∀ j : Fin d, (M * U) 0 j.succ = 0 := by
        intro a b hab ha hle
        let E := 1 - deltaMat a b
        have hE : IsElemGenProd E :=
          isElemGenProd_of_mem_elemGenSet (one_sub_deltaMat_mem_elemGenSet hab)
        have hdet' : (M * E).det ≠ 0 := by
          rw [Matrix.det_mul]; exact mul_ne_zero hdet hE.isUnimodularInt.det_ne_zero
        have hcol_eq := congrFun (col_mul_one_sub_deltaMat_eq M a b) 0
        simp only [Matrix.col_apply, Pi.sub_apply] at hcol_eq
        have hcol_ne : ∀ j : Fin (d + 1), j ≠ b → (M * E) 0 j = M 0 j := fun j hj ↦ by
          have := congrFun (col_mul_one_sub_deltaMat_ne M a hj) 0
          simpa [Matrix.col_apply] using this
        have hnonneg' : ∀ j : Fin (d + 1), 0 ≤ (M * E) 0 j := fun j ↦ by
          by_cases hjb : j = b
          · subst hjb; rw [hcol_eq]; omega
          · rw [hcol_ne j hjb]; exact hnonneg j
        let s' := ∑ j : Fin (d + 1), ((M * E) 0 j).natAbs
        have hs'_lt : s' < s := by
          rw [← hs]
          refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨b, Finset.mem_univ b, ?_⟩
          · by_cases hjb : j = b
            · subst hjb; rw [hcol_eq]; omega
            · rw [hcol_ne j hjb]
          · rw [hcol_eq]; omega
        obtain ⟨U', hU', h0, hsucc⟩ := ih s' hs'_lt (M * E) hdet' hnonneg' rfl
        exact ⟨E * U', hE.mul hU', by simpa [Matrix.mul_assoc] using h0,
          fun j ↦ by simpa [Matrix.mul_assoc] using hsucc j⟩
      rcases le_total (M 0 j₁) (M 0 j₂) with hle | hle
      · exact hstep j₁ j₂ hne h1 hle
      · exact hstep j₂ j₁ hne.symm h2 hle
    · push Not at htwo
      have hpos_ex : ∃ j₀ : Fin (d + 1), 0 < M 0 j₀ := by
        by_contra hall; push Not at hall
        exact hdet (Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ le_antisymm (hall j) (hnonneg j))
      obtain ⟨j₀, hj₀⟩ := hpos_ex
      have hother : ∀ j : Fin (d + 1), j ≠ j₀ → M 0 j = 0 :=
        fun j hj ↦ le_antisymm (htwo j₀ j hj.symm hj₀) (hnonneg j)
      refine ⟨swapMat 0 j₀, isElemGenProd_of_mem_elemGenSet (swapMat_mem_elemGenSet 0 j₀), ?_, ?_⟩
      · rw [mul_swapMat_apply, Equiv.swap_apply_left]; exact hj₀
      · intro j; rw [mul_swapMat_apply]
        by_cases hj : j.succ = j₀
        · rw [hj, Equiv.swap_apply_right]; exact hother 0 (hj ▸ (Fin.succ_ne_zero j).symm)
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hj]; exact hother j.succ hj

/-- **Positive lower-triangular factorization**: every nonsingular square integer matrix `B`
factors as `B = L * V` where `L` is positive lower triangular and `V` is a unimodular product of
elementary generators. -/
theorem exists_posLowerTriangular_mul_elemGenProd :
    ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ), B.det ≠ 0 →
      ∃ L V : Matrix (Fin d) (Fin d) ℤ,
        IsPosLowerTriangular L ∧ IsUnimodularInt V ∧ IsElemGenProd V ∧ B = L * V
  | 0, B, _ => ⟨1, 1, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, isUnimodularInt_one, isElemGenProd_one,
      by ext i; exact i.elim0⟩
  | d + 1, B, hdet => by
    obtain ⟨U₁, hU₁, hnonneg⟩ := exists_row_zero_nonneg_of_prefix (d + 1) le_rfl B
    have hdet₁ : (B * U₁).det ≠ 0 := by
      rw [Matrix.det_mul]; exact mul_ne_zero hdet hU₁.isUnimodularInt.det_ne_zero
    obtain ⟨U₂, hU₂, h00, hsucc⟩ :=
      exists_row_zero_pivot_of_nonneg _ (B * U₁) hdet₁ (fun j ↦ hnonneg j j.isLt) rfl
    let U := U₁ * U₂
    have hU : IsElemGenProd U := hU₁.mul hU₂
    let L₁ := B * U
    have hL₁00 : 0 < L₁ 0 0 := by simpa [L₁, U, Matrix.mul_assoc] using h00
    have hL₁succ : ∀ j : Fin d, L₁ 0 j.succ = 0 :=
      fun j ↦ by simpa [L₁, U, Matrix.mul_assoc] using hsucc j
    let B' : Matrix (Fin d) (Fin d) ℤ := L₁.submatrix Fin.succ Fin.succ
    have hdetL₁ : L₁.det = L₁ 0 0 * B'.det := by
      rw [Matrix.det_succ_row_zero L₁, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul]
      have hrest : ∑ j : Fin d, (-1 : ℤ) ^ (j.succ : ℕ) * L₁ 0 j.succ *
          (L₁.submatrix Fin.succ j.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hL₁succ j, mul_zero, zero_mul]
      rw [hrest, add_zero]; rfl
    have hdet' : B'.det ≠ 0 := by
      have hL₁_ne : L₁.det ≠ 0 := by
        rw [Matrix.det_mul]; exact mul_ne_zero hdet hU.isUnimodularInt.det_ne_zero
      intro hb0; rw [hb0, mul_zero] at hdetL₁; exact hL₁_ne hdetL₁
    obtain ⟨L', V', hL', hV'u, hV'e, hB'⟩ := exists_posLowerTriangular_mul_elemGenProd B' hdet'
    let L := L₁ * liftSucc V'⁻¹
    have hL_tri : IsPosLowerTriangular L := by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j =>
            simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, liftSucc_zero_succ, mul_zero,
              zero_add]
            exact Finset.sum_eq_zero fun k _ ↦ by rw [hL₁succ k, zero_mul]
        | succ i => cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j =>
            have hentry : L i.succ j.succ = L' i j := by
              simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, liftSucc_zero_succ, mul_zero,
                zero_add, liftSucc_succ_succ]
              have hmul' : (B' * V'⁻¹) i j = L' i j := by
                rw [hB', Matrix.mul_assoc, hV'u.mul_inv_cancel, Matrix.mul_one]
              simpa [B', Matrix.mul_apply] using hmul'
            rw [hentry]; exact hL'.1 i j (Fin.succ_lt_succ_iff.mp hij)
      · cases i using Fin.cases with
        | zero =>
          simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, liftSucc_zero_zero, mul_one,
            liftSucc_succ_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact hL₁00
        | succ i =>
          have hdiag : L i.succ i.succ = L' i i := by
            simp only [L, Matrix.mul_apply, Fin.sum_univ_succ, liftSucc_zero_succ, mul_zero,
              zero_add, liftSucc_succ_succ]
            have hmul' : (B' * V'⁻¹) i i = L' i i := by
              rw [hB', Matrix.mul_assoc, hV'u.mul_inv_cancel, Matrix.mul_one]
            simpa [B', Matrix.mul_apply] using hmul'
          rw [hdiag]; exact hL'.2 i
    let V := liftSucc V' * U⁻¹
    have hVe : IsElemGenProd V := (isElemGenProd_liftSucc hV'e).mul hU.inv
    refine ⟨L, V, hL_tri, hVe.isUnimodularInt, hVe, ?_⟩
    have hLV' : L * liftSucc V' = L₁ := by
      dsimp only [L]
      rw [Matrix.mul_assoc L₁, ← liftSucc_mul, hV'u.inv_mul_cancel, liftSucc_one, Matrix.mul_one]
    calc B = B * (U * U⁻¹) := by rw [hU.isUnimodularInt.mul_inv_cancel, Matrix.mul_one]
      _ = L₁ * U⁻¹ := by dsimp only [L₁]; rw [← Matrix.mul_assoc]
      _ = (L * liftSucc V') * U⁻¹ := by rw [hLV']
      _ = L * V := by rw [Matrix.mul_assoc]

private lemma isElemGenProd_one_add_sum_deltaMat {d : ℕ} (i : Fin d) (s : Finset (Fin d))
    (hi : i ∉ s) (c : Fin d → ℤ) :
    IsElemGenProd (1 + ∑ j ∈ s, c j • deltaMat i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isElemGenProd_one
  | @insert j₀ s hj₀ ih =>
    have hi_s : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    have hij₀ : i ≠ j₀ := fun h ↦ hi (h ▸ Finset.mem_insert_self j₀ s)
    have hcross : (∑ j ∈ s, c j • deltaMat i j) * (c j₀ • deltaMat i j₀) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxi : x ≠ i := fun h ↦ hi_s (h ▸ hx)
      rw [Matrix.smul_mul, Matrix.mul_smul, deltaMat_mul_deltaMat]; simp [hxi]
    have hprod : (1 + ∑ j ∈ s, c j • deltaMat i j) * (1 + c j₀ • deltaMat i j₀) =
        1 + ∑ j ∈ insert j₀ s, c j • deltaMat i j := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        hcross, add_zero, Finset.sum_insert hj₀]
      abel
    rw [← hprod]
    exact (ih hi_s).mul (isElemGenProd_one_add_zsmul_deltaMat hij₀ (c j₀))

private lemma mul_one_sub_sum_deltaMat_lt_apply {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ)
    (i₀ : Fin d) (c : Fin d → ℤ) (a b : Fin d) :
    (L * (1 - ∑ j ∈ Finset.univ.filter (· < i₀), c j • deltaMat i₀ j)) a b =
      L a b - if b < i₀ then c b * L a i₀ else 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_sum, Matrix.sum_apply]
  congr 1
  have hterm : ∀ j : Fin d, (L * (c j • deltaMat i₀ j)) a b =
      if j = b then c j * L a i₀ else 0 := fun j ↦ by
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_eq_single i₀]
    · by_cases hjb : j = b <;> simp [hjb]
    · intro k hk; simp [hk.symm]
  simp_rw [hterm]
  rw [Finset.sum_filter]
  by_cases hb : b < i₀
  · rw [Fintype.sum_eq_single b]
    · simp [hb]
    · intro j hj; simp [hj]
  · simp only [hb, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hjb : j = b
      · subst hjb; simp [hb]
      · simp [hjb]

private lemma one_add_sum_mul_one_sub_sum_eq_one {d : ℕ} (q : Fin d) (s : Finset (Fin d))
    (hq : q ∉ s) (r : Fin d → ℤ) :
    (1 + ∑ j ∈ s, r j • deltaMat q j) * (1 - ∑ j ∈ s, r j • deltaMat q j) = 1 := by
  have hsq : (∑ j ∈ s, r j • deltaMat q j) * (∑ j ∈ s, r j • deltaMat q j) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hxq : x ≠ q := fun h ↦ hq (h ▸ hx)
    rw [Matrix.smul_mul, Matrix.mul_smul, deltaMat_mul_deltaMat]; simp [hxq]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]
  abel

private lemma exists_cleared_lowerTriangular_prefix {d : ℕ} (skip : Option (Fin d)) :
    ∀ (k : ℕ) (_hk : k ≤ d) (L : Matrix (Fin d) (Fin d) ℤ),
      (∀ i j : Fin d, i < j → L i j = 0) →
      (∀ i : Fin d, (i : ℕ) < k → some i ≠ skip → L i i = 1) →
      ∃ L₁ V : Matrix (Fin d) (Fin d) ℤ,
        IsElemGenProd V ∧ L = L₁ * V ∧
        (∀ i j : Fin d, i < j → L₁ i j = 0) ∧ (∀ i : Fin d, L₁ i i = L i i) ∧
        (∀ i : Fin d, (i : ℕ) < k → some i ≠ skip →
          ∀ j : Fin d, L₁ i j = if i = j then 1 else 0) := by
  intro k hk L htri hdiag
  induction k generalizing L with
  | zero =>
    exact ⟨L, 1, isElemGenProd_one, (Matrix.mul_one L).symm, htri, fun _ ↦ rfl,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨L₀, V₀, hV₀e, hL₀_eq, htri₀, hdiag₀, hrow₀⟩ :=
      ih (Nat.le_of_succ_le hk) L htri fun i hi hne ↦ hdiag i (Nat.lt_succ_of_lt hi) hne
    let i₀ : Fin d := ⟨k, hk⟩
    by_cases hskip_eq : some i₀ = skip
    · refine ⟨L₀, V₀, hV₀e, hL₀_eq, htri₀, hdiag₀, fun i hi hne j ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hrow₀ i hlt hne j
      · exact absurd (congrArg some (Fin.ext heq) |>.trans hskip_eq) hne
    · have hi₀_diag : L₀ i₀ i₀ = 1 := by
        rw [hdiag₀ i₀]; exact hdiag i₀ (Nat.lt_succ_self k) hskip_eq
      let s := Finset.univ.filter (· < i₀)
      let c : Fin d → ℤ := fun j ↦ L₀ i₀ j
      let M := 1 - ∑ j ∈ s, c j • deltaMat i₀ j
      let Minv := 1 + ∑ j ∈ s, c j • deltaMat i₀ j
      have hi₀_not_mem : i₀ ∉ s := by simp [s]
      have hMinv_e : IsElemGenProd Minv := isElemGenProd_one_add_sum_deltaMat i₀ s hi₀_not_mem c
      have hM_Minv : M * Minv = 1 := by
        have h1 : M = 1 + ∑ j ∈ s, (-c j) • deltaMat i₀ j := by
          simp [M, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]
        have h2 : Minv = 1 - ∑ j ∈ s, (-c j) • deltaMat i₀ j := by
          simp [Minv, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]
        rw [h1, h2]; exact one_add_sum_mul_one_sub_sum_eq_one i₀ s hi₀_not_mem (-c)
      let L₁ := L₀ * M
      have hentry : ∀ a b : Fin d, L₁ a b = L₀ a b - if b < i₀ then c b * L₀ a i₀ else 0 :=
        mul_one_sub_sum_deltaMat_lt_apply L₀ i₀ c
      have htri₁ : ∀ i j : Fin d, i < j → L₁ i j = 0 := fun i j hij ↦ by
        rw [hentry]
        by_cases hji₀ : j < i₀
        · simp [hji₀, htri₀ i i₀ (lt_trans hij hji₀), htri₀ i j hij]
        · simp [hji₀, htri₀ i j hij]
      have hdiag₁ : ∀ i : Fin d, L₁ i i = L i i := fun i ↦ by
        rw [hentry]
        by_cases hii₀ : i < i₀
        · simp [hii₀, htri₀ i i₀ hii₀, hdiag₀ i]
        · simp [hii₀, hdiag₀ i]
      refine ⟨L₁, Minv * V₀, hMinv_e.mul hV₀e, ?_, htri₁, hdiag₁, fun i hi hne j ↦ ?_⟩
      · rw [hL₀_eq, ← Matrix.mul_assoc]
        congr 1; rw [Matrix.mul_assoc L₀ M Minv, hM_Minv, Matrix.mul_one]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hii₀ : i < i₀ := hlt
          rw [hentry]
          by_cases hji₀ : j < i₀
          · simp [hji₀, htri₀ i i₀ hii₀, hrow₀ i hlt hne j]
          · simp [hji₀, hrow₀ i hlt hne j]
        · have hieq : i = i₀ := Fin.ext heq
          subst hieq
          rw [hentry]
          rcases lt_trichotomy j i₀ with hjlt | rfl | hjgt
          · simp [hjlt, hjlt.ne', hi₀_diag, c]
          · simp [hi₀_diag]
          · simp [not_lt_of_gt hjgt, hjgt.ne, htri₀ i₀ j hjgt]

/-- **Generation of unimodular matrices**: every unimodular square integer matrix is a finite
product of elementary generators from `elemGenSet d`. -/
theorem isElemGenProd_of_isUnimodularInt {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ}
    (hB : IsUnimodularInt B) : IsElemGenProd B := by
  obtain ⟨L, V, hL, hVu, hVe, hEq⟩ := exists_posLowerTriangular_mul_elemGenProd B hB.det_ne_zero
  have hLdet1 : L.det = 1 := by
    have hdet_nat : L.det.natAbs = 1 := by
      have := congrArg Int.natAbs (congrArg Matrix.det hEq)
      rw [Matrix.det_mul, Int.natAbs_mul, hB, hVu] at this; simpa using this.symm
    have hpos : 0 < L.det := hL.det_pos; omega
  have hLdiag : ∀ i : Fin d, L i i = 1 := by
    rw [hL.det_eq_prod] at hLdet1
    intro i
    have hdvd : L i i ∣ ∏ j : Fin d, L j j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [hLdet1] at hdvd
    exact le_antisymm (Int.le_of_dvd zero_lt_one hdvd) (hL.2 i)
  obtain ⟨L₁, V₁, hV₁e, hL_eq, _, _, hrow⟩ :=
    exists_cleared_lowerTriangular_prefix (d := d) none d le_rfl L hL.1 fun i _ _ ↦ hLdiag i
  have hL₁ : L₁ = 1 := by
    ext i j; simpa [Matrix.one_apply] using hrow i i.isLt (by simp) j
  rw [hEq, hL_eq, hL₁, Matrix.one_mul]; exact hV₁e.mul hVe

/-! ### Prefix 0-1 vectors, `lowerRowMat`, `bottomRowMat`, and determinant-2 factorizations -/

/-- A vector `r : Fin d → ℤ` is a *prefix `0`-`1` vector* for `p : Fin d` if `r j ∈ {0, 1}` for
`j < p` and `r j = 0` for `p ≤ j`. -/
def IsPrefixZeroOneVec {d : ℕ} (p : Fin d) (r : Fin d → ℤ) : Prop :=
  (∀ j : Fin d, j < p → r j = 0 ∨ r j = 1) ∧ (∀ j : Fin d, p ≤ j → r j = 0)

/-- Definitional equation for `IsPrefixZeroOneVec`. -/
theorem isPrefixZeroOneVec_def {d : ℕ} (p : Fin d) (r : Fin d → ℤ) :
    IsPrefixZeroOneVec p r =
      ((∀ j : Fin d, j < p → r j = 0 ∨ r j = 1) ∧ (∀ j : Fin d, p ≤ j → r j = 0)) := rfl

/-- Characterization of `IsPrefixZeroOneVec`. -/
@[simp, grind =] theorem isPrefixZeroOneVec_iff {d : ℕ} {p : Fin d} {r : Fin d → ℤ} :
    IsPrefixZeroOneVec p r ↔
      (∀ j : Fin d, j < p → r j = 0 ∨ r j = 1) ∧ (∀ j : Fin d, p ≤ j → r j = 0) := Iff.rfl

/-- Matrix `L_{\vec{r}}^{(p)} = I + ∑_{j < p} r_j Δ_{p j}`. -/
def lowerRowMat {d : ℕ} (p : Fin d) (r : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  1 + ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat p j

/-- Definitional equation for `lowerRowMat`. -/
theorem lowerRowMat_def {d : ℕ} (p : Fin d) (r : Fin d → ℤ) :
    lowerRowMat p r = 1 + ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat p j := rfl

/-- Matrix `M_{\vec{r}}^{(p)} = I + ∑_{j < p} r_j Δ_{d j}` (with `d` denoting `lastFin d`). -/
def bottomRowMat {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  1 + ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat (lastFin d) j

/-- Definitional equation for `bottomRowMat`. -/
theorem bottomRowMat_def {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ) :
    bottomRowMat p r = 1 + ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat (lastFin d) j := rfl

private lemma one_add_sum_deltaMat_apply {d : ℕ} (q p : Fin d) (hq : ∀ j : Fin d, j < p → j ≠ q)
    (r : Fin d → ℤ) (a b : Fin d) :
    (1 + ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat q j) a b =
      if a = b then 1 else if a = q ∧ b < p then r b else 0 := by
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
  have hsum : (∑ j ∈ Finset.univ.filter (· < p), (r j • deltaMat q j) a b) =
      if a = q ∧ b < p then r b else 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, deltaMat_apply]
    rw [Finset.sum_filter]
    by_cases haq : a = q
    · subst haq
      by_cases hbp : b < p
      · simp only [hbp, true_and, and_true, ↓reduceIte]
        rw [Fintype.sum_eq_single b]
        · simp [hbp]
        · intro j hj; simp [hj]
      · simp only [hbp, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjb : j = b
        · subst hjb; simp [hbp]
        · simp [hjb]
    · simp only [haq, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm haq]
  rw [hsum]
  by_cases hab : a = b
  · subst hab
    have hneg : ¬ (a = q ∧ a < p) := fun ⟨h1, h2⟩ ↦ hq a h2 h1
    simp [hneg]
  · simp [hab]

/-- Entrywise evaluation of `lowerRowMat`. -/
@[simp, grind =] theorem lowerRowMat_apply {d : ℕ} (p : Fin d) (r : Fin d → ℤ) (a b : Fin d) :
    lowerRowMat p r a b = if a = b then 1 else if a = p ∧ b < p then r b else 0 :=
  one_add_sum_deltaMat_apply p p (fun _ h ↦ h.ne) r a b

/-- Entrywise evaluation of `bottomRowMat`. -/
@[simp, grind =] theorem bottomRowMat_apply {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ)
    (a b : Fin d) :
    bottomRowMat p r a b = if a = b then 1 else if a = lastFin d ∧ b < p then r b else 0 :=
  one_add_sum_deltaMat_apply (lastFin d) p (fun _ h ↦ (lt_of_lt_of_le h (le_lastFin p)).ne) r a b

/-- Every `lowerRowMat p r` is unimodular. -/
theorem isUnimodularInt_lowerRowMat {d : ℕ} (p : Fin d) (r : Fin d → ℤ) :
    IsUnimodularInt (lowerRowMat p r) :=
  isUnimodularInt_iff_isUnit_det.mpr <| Matrix.isUnit_det_of_right_inverse <|
    one_add_sum_mul_one_sub_sum_eq_one p (Finset.univ.filter (· < p)) (by simp) r

/-- Inverse formula `(L_{\vec{r}}^{(p)})⁻¹ = I - ∑_{j < p} r_j Δ_{p j}`. -/
theorem inv_lowerRowMat {d : ℕ} (p : Fin d) (r : Fin d → ℤ) :
    (lowerRowMat p r)⁻¹ = 1 - ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat p j :=
  inv_eq_of_mul_eq_one <|
    one_add_sum_mul_one_sub_sum_eq_one p (Finset.univ.filter (· < p)) (by simp) r

/-- Every `bottomRowMat p r` is unimodular. -/
theorem isUnimodularInt_bottomRowMat {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ) :
    IsUnimodularInt (bottomRowMat p r) := by
  have hnot : lastFin d ∉ Finset.univ.filter (· < p) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_lastFin p
  exact isUnimodularInt_iff_isUnit_det.mpr <| Matrix.isUnit_det_of_right_inverse <|
    one_add_sum_mul_one_sub_sum_eq_one (lastFin d) (Finset.univ.filter (· < p)) hnot r

/-- Inverse formula `(M_{\vec{r}}^{(p)})⁻¹ = I - ∑_{j < p} r_j Δ_{d j}`. -/
theorem inv_bottomRowMat {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ) :
    (bottomRowMat p r)⁻¹ =
      1 - ∑ j ∈ Finset.univ.filter (· < p), r j • deltaMat (lastFin d) j := by
  have hnot : lastFin d ∉ Finset.univ.filter (· < p) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_lastFin p
  exact inv_eq_of_mul_eq_one <|
    one_add_sum_mul_one_sub_sum_eq_one (lastFin d) (Finset.univ.filter (· < p)) hnot r

/-- `bottomRowMat p r` is a finite product of elementary generators. -/
theorem isElemGenProd_bottomRowMat {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ) :
    IsElemGenProd (bottomRowMat p r) := by
  have hnot : lastFin d ∉ Finset.univ.filter (· < p) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact le_lastFin p
  rw [bottomRowMat_def]
  exact isElemGenProd_one_add_sum_deltaMat (lastFin d) (Finset.univ.filter (· < p)) hnot r

/-- Conjugation identity `I_{p d} * L_{\vec{r}}^{(p)} * I_{p d} = M_{\vec{r}}^{(p)}`. -/
theorem swapMat_mul_lowerRowMat_mul_swapMat {d : ℕ} [NeZero d] (p : Fin d) (r : Fin d → ℤ) :
    swapMat p (lastFin d) * lowerRowMat p r * swapMat p (lastFin d) = bottomRowMat p r := by
  rw [lowerRowMat_def, bottomRowMat_def, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
    swapMat_mul_swapMat, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjp : j < p := (Finset.mem_filter.mp hj).2
  have hj_ne_last : j ≠ lastFin d := (lt_of_lt_of_le hjp (le_lastFin p)).ne
  rw [Matrix.mul_smul, Matrix.smul_mul, swapMat_mul_deltaMat_mul_swapMat,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hjp.ne hj_ne_last]

private lemma exists_unique_two_of_prod_eq_two {d : ℕ} (f : Fin d → ℤ)
    (hfpos : ∀ i : Fin d, 0 < f i) (hprod : ∏ i : Fin d, f i = 2) :
    ∃ p : Fin d, f p = 2 ∧ ∀ i : Fin d, i ≠ p → f i = 1 := by
  have hex : ∃ p : Fin d, f p ≠ 1 := by
    by_contra hall; push Not at hall
    have h1 : ∏ i : Fin d, f i = 1 := Finset.prod_eq_one fun i _ ↦ hall i
    omega
  obtain ⟨p, hpne⟩ := hex
  have hdvd : f p ∣ 2 := by rw [← hprod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hpn : (f p).natAbs ∣ 2 := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have hp2_nat : (f p).natAbs = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hpn with h1 | h2
    · exact absurd (by rw [← Int.natAbs_of_nonneg (hfpos p).le, h1]; rfl) hpne
    · exact h2
  have hp2 : f p = 2 := by rw [← Int.natAbs_of_nonneg (hfpos p).le, hp2_nat]; rfl
  refine ⟨p, hp2, fun i hi ↦ ?_⟩
  have hprod_erase : (∏ j ∈ Finset.univ.erase p, f j) * f p = 2 := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ p), hprod]
  rw [hp2] at hprod_erase
  have hprod1 : ∏ j ∈ Finset.univ.erase p, f j = 1 := by omega
  have hdvd_i : f i ∣ 1 := by
    rw [← hprod1]; exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  exact le_antisymm (Int.le_of_dvd zero_lt_one hdvd_i) (hfpos i)

/-- **Factorizations of determinant-`±2` matrices**: every integral square matrix `B` with
`|det B| = 2` admits factorizations
`B = L_{\vec{r}}^{(p)} D_p V`, `B = I_{p d} M_{\vec{r}}^{(p)} D_d U`, and
`B = VL.prod * D_d * UL.prod` with `r` a prefix `0`-`1` vector, `V, U ∈ 𝔐`, and `VL, UL ⊆ 𝔊`. -/
theorem exists_det_two_factorizations {d : ℕ} [NeZero d] (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : B.det.natAbs = 2) :
    ∃ (p : Fin d) (r : Fin d → ℤ) (V U : Matrix (Fin d) (Fin d) ℤ)
      (VL UL : List (Matrix (Fin d) (Fin d) ℤ)),
      IsPrefixZeroOneVec p r ∧ IsUnimodularInt V ∧ IsUnimodularInt U ∧
      (∀ G ∈ VL, G ∈ elemGenSet d) ∧ (∀ G ∈ UL, G ∈ elemGenSet d) ∧
      B = lowerRowMat p r * doubleMat p * V ∧
      B = swapMat p (lastFin d) * bottomRowMat p r * doubleMat (lastFin d) * U ∧
      B = VL.prod * doubleMat (lastFin d) * UL.prod := by
  have hBne : B.det ≠ 0 := by omega
  obtain ⟨L, V₀, hL, hV₀u, hV₀e, hB_eq⟩ := exists_posLowerTriangular_mul_elemGenProd B hBne
  have hLdet2 : L.det = 2 := by
    have hnat : L.det.natAbs = 2 := by
      have := congrArg Int.natAbs (congrArg Matrix.det hB_eq)
      rw [Matrix.det_mul, Int.natAbs_mul, hB, hV₀u, mul_one] at this; exact this.symm
    have hpos : 0 < L.det := hL.det_pos; omega
  obtain ⟨p, hp2, hother1⟩ := exists_unique_two_of_prod_eq_two (fun i ↦ L i i) hL.2
    (by rw [← hL.det_eq_prod, hLdet2])
  obtain ⟨L₁, V₁, hV₁e, hL_eq, htri₁, hdiag₁, hrow₁⟩ :=
    exists_cleared_lowerTriangular_prefix (some p) d le_rfl L hL.1 fun i _ hne ↦
      hother1 i (fun h ↦ hne (congrArg some h))
  have hL₁pp : L₁ p p = 2 := (hdiag₁ p).trans hp2
  let r : Fin d → ℤ := fun j ↦ if j < p then L₁ p j % 2 else 0
  let m : Fin d → ℤ := fun j ↦ if j < p then L₁ p j / 2 else 0
  have hr_vec : IsPrefixZeroOneVec p r := ⟨fun j hj ↦ by
    have h0 : 0 ≤ L₁ p j % 2 := Int.emod_nonneg _ (by norm_num)
    have h2 : L₁ p j % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    simp only [r, hj, ↓reduceIte]; omega,
    fun j hj ↦ by simp [r, not_lt_of_ge hj]⟩
  let s := Finset.univ.filter (· < p)
  have hp_not_mem : p ∉ s := by simp [s]
  let M := 1 + ∑ j ∈ s, m j • deltaMat p j
  let Minv := 1 - ∑ j ∈ s, m j • deltaMat p j
  have hMe : IsElemGenProd M := isElemGenProd_one_add_sum_deltaMat p s hp_not_mem m
  have hL₁_eq : L₁ * Minv = lowerRowMat p r * doubleMat p := by
    ext a b
    rw [mul_one_sub_sum_deltaMat_lt_apply]
    have hmul_double : (lowerRowMat p r * doubleMat p) a b =
        lowerRowMat p r a b * if b = p then 2 else 1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single b]
      · simp [doubleMat_apply]
      · intro k hk; simp [doubleMat_apply, hk]
    rw [hmul_double]
    by_cases hap : a = p
    · subst hap
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · simp [hlt, hlt.ne', hL₁pp, m, r]; omega
      · simp [hL₁pp]
      · simp [not_lt_of_gt hgt, hgt.ne, htri₁ a b hgt]
    · have hrow_a := hrow₁ a a.isLt (fun h ↦ hap (Option.some.inj h))
      rw [hrow_a p, hrow_a b]
      by_cases hab : a = b
      · subst hab; simp [hap]
      · simp [hab, hap]
  let V := M * V₁ * V₀
  have hVe : IsElemGenProd V := (hMe.mul hV₁e).mul hV₀e
  have hVu : IsUnimodularInt V := hVe.isUnimodularInt
  have hMinv_M : Minv * M = 1 := by
    have hM' : M = 1 - ∑ j ∈ s, (-m j) • deltaMat p j := by
      simp [M, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]
    have hMinv' : Minv = 1 + ∑ j ∈ s, (-m j) • deltaMat p j := by
      simp [Minv, sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]
    rw [hMinv', hM']; exact one_add_sum_mul_one_sub_sum_eq_one p s hp_not_mem (-m)
  have hB1 : B = lowerRowMat p r * doubleMat p * V := by
    calc B = L₁ * V₁ * V₀ := by rw [hB_eq, hL_eq]
      _ = (L₁ * (Minv * M)) * V₁ * V₀ := by rw [hMinv_M, Matrix.mul_one]
      _ = (L₁ * Minv) * (M * V₁ * V₀) := by simp [Matrix.mul_assoc]
      _ = lowerRowMat p r * doubleMat p * V := by rw [hL₁_eq]
  let U := swapMat p (lastFin d) * V
  have hUe : IsElemGenProd U :=
    (isElemGenProd_of_mem_elemGenSet (swapMat_mem_elemGenSet p (lastFin d))).mul hVe
  have hUu : IsUnimodularInt U := hUe.isUnimodularInt
  have hB2 : B = swapMat p (lastFin d) * bottomRowMat p r * doubleMat (lastFin d) * U := by
    rw [hB1]
    calc lowerRowMat p r * doubleMat p * V
        = (swapMat p (lastFin d) * swapMat p (lastFin d)) * lowerRowMat p r *
            ((swapMat p (lastFin d) * swapMat p (lastFin d)) * doubleMat p *
              ((swapMat p (lastFin d) * swapMat p (lastFin d)) * V)) := by
          simp only [swapMat_mul_swapMat, Matrix.one_mul, Matrix.mul_assoc]
      _ = swapMat p (lastFin d) *
            (swapMat p (lastFin d) * lowerRowMat p r * swapMat p (lastFin d)) *
            (swapMat p (lastFin d) * doubleMat p * swapMat p (lastFin d)) *
            (swapMat p (lastFin d) * V) := by simp only [Matrix.mul_assoc]
      _ = swapMat p (lastFin d) * bottomRowMat p r * doubleMat (lastFin d) * U := by
          rw [swapMat_mul_lowerRowMat_mul_swapMat, swapMat_mul_doubleMat_mul_swapMat]
  have hVLe : IsElemGenProd (swapMat p (lastFin d) * bottomRowMat p r) :=
    (isElemGenProd_of_mem_elemGenSet (swapMat_mem_elemGenSet p (lastFin d))).mul
      (isElemGenProd_bottomRowMat p r)
  rcases hVLe with ⟨VL, hVL_mem, hVL_prod⟩
  rcases hUe with ⟨UL, hUL_mem, hUL_prod⟩
  refine ⟨p, r, V, U, VL, UL, hr_vec, hVu, hUu, hVL_mem, hUL_mem, hB1, hB2, ?_⟩
  rw [hVL_prod, hUL_prod]; exact hB2

end TriangularFactorization

end Papers.arxiv_1608_00208
