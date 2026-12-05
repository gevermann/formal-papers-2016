module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_01936.MatrixReductionSteps

/-!
# Block Matrix Congruence and Rank Helpers for Lemma 2.8 (`arXiv:1604.01936`)

This module provides block-diagonal `GL` embeddings (`blockDiagTopMat`, `blockDiagTopGL`),
column-elimination matrices (`colElimMat`, `colElimGL`), Frobenius-inverse matrix constructors
(`frobInvMat`), and linear-algebraic rank bounds used in the proof of Lemma 2.8 and
Theorem 1.2 in `MatrixReduction.lean`.

## Main declarations

- `Papers.arxiv_1604_01936.blockDiagTopMat`,
  `Papers.arxiv_1604_01936.blockDiagTopGL`,
  `Papers.arxiv_1604_01936.blockDiagTopGL_conj_blockMatrixB`:
  block-diagonal extension `diag(T, I_{n + 1 - s})` and its Hermitian-congruence action on `B_s`.
- `Papers.arxiv_1604_01936.colElimMat`,
  `Papers.arxiv_1604_01936.colElimGL`:
  unipotent upper-triangular matrix eliminating row `s - 1` of a singular `s × s` top block.
- `Papers.arxiv_1604_01936.frobInvMat`,
  `Papers.arxiv_1604_01936.frobMatrix_frobInvMat`,
  `Papers.arxiv_1604_01936.det_frobInvMat_ne_zero`:
  entrywise `q`-th root of `Q⁻¹` over an algebraically closed field.
- `Papers.arxiv_1604_01936.rank_lt_n_of_row_zero_and_col_last_zero`,
  `Papers.arxiv_1604_01936.exists_gl_col_last_eq`:
  kernel/rank bound for matrices with a zero row and zero last column, and `GL` construction with
  prescribed nonzero last column.
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix

section BlockDiagAndElimination

/-- Block-diagonal `(n + 1) × (n + 1)` matrix `diag(T, I_{n + 1 - s})` extending an `s × s`
matrix `T` (`s ≤ n`). -/
def blockDiagTopMat {R : Type*} [Zero R] [One R] {n s : ℕ}
    (_hs : s ≤ n) (T : Matrix (Fin s) (Fin s) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < s then if hj : (j : ℕ) < s then T ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

/-- Definitional unfolding of `blockDiagTopMat`. -/
theorem blockDiagTopMat_def {R : Type*} [Zero R] [One R] {n s : ℕ}
    (hs : s ≤ n) (T : Matrix (Fin s) (Fin s) R) :
    blockDiagTopMat hs T = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < s then if hj : (j : ℕ) < s then T ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then 1 else 0 := by rfl

/-- Entry formula for `blockDiagTopMat`. -/
@[simp]
theorem blockDiagTopMat_apply {R : Type*} [Zero R] [One R] {n s : ℕ}
    (hs : s ≤ n) (T : Matrix (Fin s) (Fin s) R) (i j : Fin (n + 1)) :
    blockDiagTopMat hs T i j =
      if hi : (i : ℕ) < s then if hj : (j : ℕ) < s then T ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then 1 else 0 := by rfl

/-- Determinant of `blockDiagTopMat hs T` equals `T.det`. -/
theorem det_blockDiagTopMat {R : Type*} [CommRing R] {n s : ℕ} (hs : s ≤ n)
    (T : Matrix (Fin s) (Fin s) R) : (blockDiagTopMat hs T).det = T.det := by
  let e : Fin s ⊕ Fin (n + 1 - s) ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have hl_val : ∀ i : Fin s, ((e (Sum.inl i) : Fin (n + 1)) : ℕ) = i := fun i ↦ by simp [e]
  have hr_val : ∀ i : Fin (n + 1 - s), ((e (Sum.inr i) : Fin (n + 1)) : ℕ) = s + i :=
    fun i ↦ by simp [e]
  have hsub : (blockDiagTopMat hs T).submatrix e e =
      Matrix.fromBlocks T 0 0 (1 : Matrix (Fin (n + 1 - s)) (Fin (n + 1 - s)) R) := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, blockDiagTopMat_apply]
      rw [dite_eq_left (by rw [hl_val]; exact i.isLt),
        dite_eq_left (by rw [hl_val]; exact j.isLt)]
      congr 1
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        blockDiagTopMat_apply]
      rw [dite_eq_left (by rw [hl_val]; exact i.isLt),
        dite_eq_right (by rw [hr_val]; omega)]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        blockDiagTopMat_apply]
      rw [dite_eq_right (by rw [hr_val]; omega),
        ite_eq_right (fun h ↦ by have := congrArg Fin.val h; rw [hr_val, hl_val] at this; omega)]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        blockDiagTopMat_apply]
      rw [dite_eq_right (by rw [hr_val]; omega)]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, e.injective.ne]
  rw [← Matrix.det_submatrix_equiv_self e (blockDiagTopMat hs T), hsub,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Invertible block-diagonal lift `diag(T, I_{n + 1 - s}) : GL (Fin (n + 1)) k` of
`T : GL (Fin s) k`. -/
noncomputable def blockDiagTopGL {k : Type*} [Field k] {n s : ℕ} (hs : s ≤ n)
    (T : GL (Fin s) k) : GL (Fin (n + 1)) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (blockDiagTopMat hs (T : Matrix (Fin s) (Fin s) k))
    (by rw [det_blockDiagTopMat]; exact T.det.ne_zero)

/-- Definitional unfolding of `blockDiagTopGL`. -/
theorem blockDiagTopGL_def {k : Type*} [Field k] {n s : ℕ} (hs : s ≤ n)
    (T : GL (Fin s) k) :
    blockDiagTopGL hs T = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (blockDiagTopMat hs (T : Matrix (Fin s) (Fin s) k))
      (by rw [det_blockDiagTopMat]; exact T.det.ne_zero) := by rfl

/-- Underlying matrix of `blockDiagTopGL hs T`. -/
@[simp]
theorem coe_blockDiagTopGL {k : Type*} [Field k] {n s : ℕ} (hs : s ≤ n)
    (T : GL (Fin s) k) :
    ((blockDiagTopGL hs T : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      blockDiagTopMat hs (T : Matrix (Fin s) (Fin s) k) := by rfl

/-- Hermitian congruence by `blockDiagTopGL hs TD` reduces `blockMatrixB k n s D b` to
`blockMatrixP k n s (b ᵥ* TD^(q))` whenever `TDᵀ * D * TD^(q) = 1` and `0 < q`. -/
theorem blockDiagTopGL_conj_blockMatrixB {k : Type*} [Field k] {q n s : ℕ} (hq : 0 < q)
    (hs : s ≤ n) (TD : GL (Fin s) k) (D : Matrix (Fin s) (Fin s) k) (b : Fin s → k)
    (hTD : (TD : Matrix (Fin s) (Fin s) k)ᵀ * D *
      frobMatrix q (TD : Matrix (Fin s) (Fin s) k) = 1) :
    ((blockDiagTopGL hs TD : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *
        blockMatrixB k n s D b *
        frobMatrix q (blockDiagTopGL hs TD : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      blockMatrixP k n s (b ᵥ* frobMatrix q (TD : Matrix (Fin s) (Fin s) k)) := by
  let T := blockDiagTopMat hs (TD : Matrix (Fin s) (Fin s) k)
  change Tᵀ * blockMatrixB k n s D b * frobMatrix q T = _
  ext i j
  rw [hermitianConj_apply, blockMatrixP_apply]
  by_cases hi : (i : ℕ) < s
  · have hcol_sum : ∀ y : Fin (n + 1),
        (∑ x : Fin (n + 1), T x i * blockMatrixB k n s D b x y) =
          if hy : (y : ℕ) < s then
            ((TD : Matrix (Fin s) (Fin s) k)ᵀ * D) ⟨i, hi⟩ ⟨y, hy⟩
          else 0 := by
      intro y
      by_cases hy : (y : ℕ) < s
      · simp only [hy, ↓reduceDIte]
        have hsplit : (∑ x : Fin (n + 1), T x i * blockMatrixB k n s D b x y) =
            ∑ m : Fin s, T ⟨m, by omega⟩ i * blockMatrixB k n s D b ⟨m, by omega⟩ y := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : Fin (n + 1) ↦ (x : ℕ) < s)]
          have hrem : (∑ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ ¬ (x : ℕ) < s),
              T x i * blockMatrixB k n s D b x y) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx' : ¬ (x : ℕ) < s := (Finset.mem_filter.mp hx).2
              have hxi : x ≠ i := fun h ↦ hx' (h ▸ hi)
              simp [T, blockDiagTopMat_apply, hx', hxi]
          rw [hrem, add_zero]
          refine (Finset.sum_bij (fun (m : Fin s) _ ↦ ⟨m, by omega⟩) ?_ ?_ ?_ ?_).symm
          · intro m _; simp [m.isLt]
          · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          · intro x hx
            exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro m _; rfl
        rw [hsplit, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hBm := @blockMatrixB_row_lt k _ _ n s D b ⟨m, by omega⟩ y m.isLt
        rw [hBm, dite_eq_left hy]
        simp only [T, blockDiagTopMat_apply, Matrix.transpose_apply]
        rw [dite_eq_left m.isLt, dite_eq_left hi]
      · simp only [hy, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : (x : ℕ) < s
        · rw [@blockMatrixB_row_lt k _ _ n s D b x y hx, dite_eq_right hy, mul_zero]
        · have hxi : x ≠ i := fun h ↦ hx (h ▸ hi)
          simp [T, blockDiagTopMat_apply, hx, hxi]
    have hcomm : (∑ x : Fin (n + 1), T x i *
          ∑ y : Fin (n + 1), blockMatrixB k n s D b x y * T y j ^ q) =
        ∑ y : Fin (n + 1), (∑ x : Fin (n + 1), T x i * blockMatrixB k n s D b x y) *
          T y j ^ q := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]; exact Finset.sum_comm
    rw [hcomm]; simp_rw [hcol_sum]
    by_cases hj : (j : ℕ) < s
    · have hsum_s : (∑ y : Fin (n + 1),
          (if hy : (y : ℕ) < s then
            ((TD : Matrix (Fin s) (Fin s) k)ᵀ * D) ⟨i, hi⟩ ⟨y, hy⟩ else 0) * T y j ^ q) =
          (((TD : Matrix (Fin s) (Fin s) k)ᵀ * D *
            frobMatrix q (TD : Matrix (Fin s) (Fin s) k)) ⟨i, hi⟩ ⟨j, hj⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Fin (n + 1) ↦ (y : ℕ) < s)]
        have hrem : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ ¬ (y : ℕ) < s),
            (if hy : (y : ℕ) < s then ((TD : Matrix (Fin s) (Fin s) k)ᵀ * D) ⟨i, hi⟩ ⟨y, hy⟩
              else 0) * T y j ^ q) = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
        rw [hrem, add_zero, Matrix.mul_apply]
        refine (Finset.sum_bij (fun (m : Fin s) _ ↦ ⟨m, by omega⟩) ?_ ?_ ?_ ?_).symm
        · intro m _; simp [m.isLt]
        · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro m _
          rw [dite_eq_left m.isLt, frobMatrix_apply]
          simp only [T, blockDiagTopMat_apply]
          rw [dite_eq_left m.isLt, dite_eq_left hj]
      rw [hsum_s, hTD, Matrix.one_apply, ite_eq_left hi]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : (⟨i, hi⟩ : Fin s) ≠ ⟨j, hj⟩ :=
          fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hij, hij']
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [ite_eq_left hi, ite_eq_right hij]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : (y : ℕ) < s
      · have hTy : T y j = 0 := by simp [T, blockDiagTopMat_apply, hy, hj]
        rw [hTy, zero_pow hq.ne', mul_zero]
      · simp [hy]
  · by_cases hi2 : (i : ℕ) = s
    · have hTx : ∀ x : Fin (n + 1), T x i = if x = i then 1 else 0 := fun x ↦ by
        by_cases hxi : x = i
        · subst hxi; simp [T, blockDiagTopMat_apply, hi]
        · by_cases hx : (x : ℕ) < s <;> simp [T, blockDiagTopMat_apply, hx, hi, hxi]
      rw [Finset.sum_eq_single i
        (fun x _ hxi ↦ by rw [hTx x, ite_eq_right hxi, zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ i)).elim), hTx i, ite_eq_left rfl, one_mul]
      by_cases hj : (j : ℕ) < s
      · rw [ite_eq_right hi, ite_eq_left hi2, dite_eq_left hj, Matrix.vecMul, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y : Fin (n + 1) ↦ (y : ℕ) < s)]
        have hrem : (∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) ↦ ¬ (y : ℕ) < s),
            blockMatrixB k n s D b i y * T y j ^ q) = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            rw [@blockMatrixB_row_eq k _ _ n s D b i y hi2,
              dite_eq_right (Finset.mem_filter.mp hy).2, zero_mul]
        rw [hrem, add_zero]
        refine (Finset.sum_bij (fun (m : Fin s) _ ↦ ⟨m, by omega⟩) ?_ ?_ ?_ ?_).symm
        · intro m _; simp [m.isLt]
        · intro a _ b' _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro y hy; exact ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro m _
          rw [@blockMatrixB_row_eq k _ _ n s D b i ⟨m, by omega⟩ hi2, dite_eq_left m.isLt,
            frobMatrix_apply]
          simp only [T, blockDiagTopMat_apply]
          rw [dite_eq_left m.isLt, dite_eq_left hj]
      · rw [ite_eq_right hi, ite_eq_left hi2, dite_eq_right hj]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : (y : ℕ) < s
        · have hTy : T y j = 0 := by simp [T, blockDiagTopMat_apply, hy, hj]
          rw [hTy, zero_pow hq.ne', mul_zero]
        · rw [@blockMatrixB_row_eq k _ _ n s D b i y hi2, dite_eq_right hy, zero_mul]
    · have hi3 : s < (i : ℕ) := by omega
      have hTx : ∀ x : Fin (n + 1), T x i = if x = i then 1 else 0 := fun x ↦ by
        by_cases hxi : x = i
        · subst hxi; simp [T, blockDiagTopMat_apply, hi]
        · by_cases hx : (x : ℕ) < s <;> simp [T, blockDiagTopMat_apply, hx, hi, hxi]
      rw [Finset.sum_eq_single i
        (fun x _ hxi ↦ by rw [hTx x, ite_eq_right hxi, zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ i)).elim), hTx i, ite_eq_left rfl, one_mul]
      simp_rw [@blockMatrixB_row_gt k _ _ n s D b i _ hi3]
      by_cases hij : s ≤ (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
      · have hjnot : ¬ (j : ℕ) < s := by omega
        have hTy : T j j = 1 := by simp [T, blockDiagTopMat_apply, hjnot]
        rw [ite_eq_right hi, ite_eq_right hi2, ite_eq_left hij, Finset.sum_eq_single j]
        · rw [ite_eq_left hij.2, one_mul, hTy, one_pow]
        · intro y _ hyj
          have hij' : (i : ℕ) ≠ (y : ℕ) + 1 := fun h ↦ hyj (Fin.ext (by omega))
          rw [ite_eq_right hij', zero_mul]
        · intro hj'; exact (hj' (Finset.mem_univ _)).elim
      · rw [ite_eq_right hi, ite_eq_right hi2, ite_eq_right hij]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hiy : (i : ℕ) = (y : ℕ) + 1
        · have hys : s ≤ (y : ℕ) := by omega
          have hyj : y ≠ j := fun h ↦ hij ⟨h ▸ hys, h ▸ hiy⟩
          have hTy0 : T y j = 0 := by
            simp only [T, blockDiagTopMat_apply]
            rw [dite_eq_right (by omega), ite_eq_right hyj]
          rw [hTy0, zero_pow hq.ne', mul_zero]
        · rw [ite_eq_right hiy, zero_mul]

/-- Upper-triangular column-elimination matrix `colElimMat hs1 hs w` adding `-w i` times
column `i` (`i < s - 1`) to column `s - 1`. -/
def colElimMat {R : Type*} [Ring R] {n s : ℕ} (_hs1 : 1 ≤ s) (_hs : s ≤ n)
    (w : Fin (s - 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if i = j then 1
    else if hi : (i : ℕ) < s - 1 ∧ (j : ℕ) = s - 1 then -w ⟨i, hi.1⟩ else 0

/-- Definitional unfolding of `colElimMat`. -/
theorem colElimMat_def {R : Type*} [Ring R] {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (w : Fin (s - 1) → R) :
    colElimMat hs1 hs w = Matrix.of fun (i j : Fin (n + 1)) ↦
      if i = j then 1
      else if hi : (i : ℕ) < s - 1 ∧ (j : ℕ) = s - 1 then -w ⟨i, hi.1⟩ else 0 := by rfl

/-- Entry formula for `colElimMat`. -/
@[simp]
theorem colElimMat_apply {R : Type*} [Ring R] {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (w : Fin (s - 1) → R) (i j : Fin (n + 1)) :
    colElimMat hs1 hs w i j =
      if i = j then 1
      else if hi : (i : ℕ) < s - 1 ∧ (j : ℕ) = s - 1 then -w ⟨i, hi.1⟩ else 0 := by rfl

/-- Determinant of `colElimMat hs1 hs w` is `1`. -/
theorem det_colElimMat {R : Type*} [CommRing R] {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (w : Fin (s - 1) → R) : (colElimMat hs1 hs w).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ ↦ ?_; simp [colElimMat_apply]
  · intro i j hji
    rw [colElimMat_apply]
    have hne : i ≠ j := ne_of_gt hji
    have hnot : ¬ ((i : ℕ) < s - 1 ∧ (j : ℕ) = s - 1) := by
      rintro ⟨h1, h2⟩; have : (j : ℕ) < (i : ℕ) := hji; omega
    simp [hne, hnot]

/-- Invertible column-elimination matrix `colElimGL hs1 hs w : GL (Fin (n + 1)) k`. -/
noncomputable def colElimGL {k : Type*} [Field k] {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (w : Fin (s - 1) → k) : GL (Fin (n + 1)) k :=
  glOfDetEqOne (colElimMat hs1 hs w) (det_colElimMat hs1 hs w)

/-- Definitional unfolding of `colElimGL`. -/
theorem colElimGL_def {k : Type*} [Field k] {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (w : Fin (s - 1) → k) :
    colElimGL hs1 hs w = glOfDetEqOne (colElimMat hs1 hs w) (det_colElimMat hs1 hs w) := by rfl

/-- Underlying matrix of `colElimGL hs1 hs w`. -/
@[simp]
theorem coe_colElimGL {k : Type*} [Field k] {n s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n)
    (w : Fin (s - 1) → k) :
    ((colElimGL hs1 hs w : GL (Fin (n + 1)) k) : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      colElimMat hs1 hs w := by
  rw [colElimGL_def, coe_glOfDetEqOne]

end BlockDiagAndElimination

section RankAndFrobInverse

/-- If an `(n + 1) × (n + 1)` matrix `M` has a zero last column and a nonzero kernel vector `u`
with `u (Fin.last n) = 0`, then `M.rank < n`. -/
theorem rank_lt_n_of_row_zero_and_col_last_zero {k : Type*} [Field k] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (hc : ∀ i, M i (Fin.last n) = 0)
    (u : Fin (n + 1) → k) (hu : u ≠ 0) (hu_last : u (Fin.last n) = 0) (hMu : M *ᵥ u = 0) :
    M.rank < n := by
  have hMe : M *ᵥ (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k) = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hc]
  have hli : LinearIndependent k ![u, (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc_sum i
    have hsum : c 0 • u + c 1 • (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k) = 0 := by
      simpa [Fin.sum_univ_two] using hc_sum
    have hlast := congrFun hsum (Fin.last n)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_last, mul_zero, zero_add,
      Pi.single_eq_same, mul_one, Pi.zero_apply] at hlast
    rw [hlast, zero_smul, add_zero] at hsum
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu
    fin_cases i <;> [exact hc0; exact hlast]
  have hle_ker : Submodule.span k
      (Set.range ![u, (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k)]) ≤
      LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  have hdim_ker : 2 ≤ Module.finrank k (LinearMap.ker M.mulVecLin) := by
    have h := Submodule.finrank_mono hle_ker
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at h
  have hrk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrk
  change M.rank + Module.finrank k (LinearMap.ker M.mulVecLin) = n + 1 at hrk
  omega

/-- Entrywise `q`-th root of `Q⁻¹` over an algebraically closed field `k` (`0 < q`). -/
noncomputable def frobInvMat {k : Type*} [Field k] [IsAlgClosed k] (q m : ℕ) (hq : 0 < q)
    (Q : Matrix (Fin m) (Fin m) k) : Matrix (Fin m) (Fin m) k :=
  Matrix.of fun i j ↦ (exists_pow_eq_of_isAlgClosed (k := k) hq (Q⁻¹ i j)).choose

/-- Definitional unfolding of `frobInvMat`. -/
theorem frobInvMat_def {k : Type*} [Field k] [IsAlgClosed k] (q m : ℕ) (hq : 0 < q)
    (Q : Matrix (Fin m) (Fin m) k) :
    frobInvMat q m hq Q =
      Matrix.of fun i j ↦ (exists_pow_eq_of_isAlgClosed (k := k) hq (Q⁻¹ i j)).choose := by rfl

/-- Entry formula for `frobInvMat`. -/
@[simp]
theorem frobInvMat_apply {k : Type*} [Field k] [IsAlgClosed k] (q m : ℕ) (hq : 0 < q)
    (Q : Matrix (Fin m) (Fin m) k) (i j : Fin m) :
    frobInvMat q m hq Q i j = (exists_pow_eq_of_isAlgClosed (k := k) hq (Q⁻¹ i j)).choose := by rfl

/-- `frobMatrix q (frobInvMat q m hq Q) = Q⁻¹`. -/
theorem frobMatrix_frobInvMat {k : Type*} [Field k] [IsAlgClosed k] (q m : ℕ) (hq : 0 < q)
    (Q : Matrix (Fin m) (Fin m) k) : frobMatrix q (frobInvMat q m hq Q) = Q⁻¹ := by
  ext i j
  rw [frobMatrix_apply, frobInvMat_apply]
  exact (exists_pow_eq_of_isAlgClosed (k := k) hq (Q⁻¹ i j)).choose_spec

/-- If `Q.det ≠ 0`, then `(frobInvMat (p ^ e) m hq Q).det ≠ 0`. -/
theorem det_frobInvMat_ne_zero {k : Type*} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e m : ℕ) {Q : Matrix (Fin m) (Fin m) k} (hQ : Q.det ≠ 0) :
    (frobInvMat (p ^ e) m (pow_pos (Fact.out : p.Prime).pos e) Q).det ≠ 0 := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  intro h0
  have h1 : (frobMatrix (p ^ e) (frobInvMat (p ^ e) m hq Q)).det = 0 := by
    rw [det_frobMatrix p e, h0, zero_pow hq.ne']
  rw [frobMatrix_frobInvMat, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h1
  exact inv_ne_zero hQ h1

/-- Any nonzero vector `w : Fin (n + 1) → k` occurs as the last column of some
`T : GL (Fin (n + 1)) k`. -/
theorem exists_gl_col_last_eq {k : Type*} [Field k] {n : ℕ} (w : Fin (n + 1) → k)
    (hw : w ≠ 0) :
    ∃ T : GL (Fin (n + 1)) k, (T : Matrix (Fin (n + 1)) (Fin (n + 1)) k).col (Fin.last n) = w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) k := Matrix.of fun i j ↦
    if j = Fin.last n then w (Equiv.swap i₀ (Fin.last n) i) else if i = j then 1 else 0
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    ((swapGL i₀ (Fin.last n) : GL (Fin (n + 1)) k) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) k) * W
  have hW_det : W.det = w i₀ := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n))]
      have hlast : W (Fin.last n) (Fin.last n) = w i₀ := by simp [W]
      have hrest : (∏ x ∈ Finset.univ.erase (Fin.last n), W x x) = 1 :=
        Finset.prod_eq_one fun x hx ↦ by
          have hx' := Finset.ne_of_mem_erase hx; simp [W, hx']
      rw [hlast, hrest, mul_one]
    · intro i j hji
      have hne : i ≠ j := ne_of_gt hji
      have hj_ne : j ≠ Fin.last n := fun h ↦ by
        subst h; exact absurd hji (Fin.le_last i).not_gt
      simp [W, hne, hj_ne]
  have hM_det : M.det ≠ 0 := by
    rw [show M = ((swapGL i₀ (Fin.last n) : GL (Fin (n + 1)) k) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) k) * W from rfl,
      Matrix.det_mul, hW_det]
    exact mul_ne_zero (swapGL i₀ (Fin.last n) : GL (Fin (n + 1)) k).det.ne_zero hi₀
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_det, ?_⟩
  ext i
  change M i (Fin.last n) = w i
  rw [show M = ((swapGL i₀ (Fin.last n) : GL (Fin (n + 1)) k) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) k) * W from rfl, Matrix.mul_apply,
    Finset.sum_eq_single (Equiv.swap i₀ (Fin.last n) i)]
  · simp [W, coe_swapGL]
  · intro x _ hx
    have hne : i ≠ Equiv.swap i₀ (Fin.last n) x := fun h ↦
      hx (by simpa using congrArg (Equiv.swap i₀ (Fin.last n)) h.symm)
    simp [coe_swapGL, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end RankAndFrobInverse

end Papers.arxiv_1604_01936
