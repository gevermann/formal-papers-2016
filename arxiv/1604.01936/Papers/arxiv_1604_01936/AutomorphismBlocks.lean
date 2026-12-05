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

public import Papers.arxiv_1604_01936.IrreducibilityAndComponents

/-!
# Block Matrices and Normalization Helpers for Automorphisms (`arXiv:1604.01936`)

This module defines the block matrix and `GL` constructors used in the characterization of
`Aut(X_s)` in §3 (Theorem 1.5, `Thesis.tex:82-106`) of Thanh Hoai Hoang,
*"Degeneration of Fermat hypersurfaces in positive characteristic"* (`arXiv:1604.01936`) under
standard Lean axioms, together with shared block-entry, determinant, and normalization lemmas.

## Main declarations

- `Papers.arxiv_1604_01936.autTopBlockMat`, `Papers.arxiv_1604_01936.autTopBlockGL`:
  block matrices `[[T, 0], [u, 1]]` for `Aut(X_n)`.
- `Papers.arxiv_1604_01936.autSubOneBlockMat`, `Papers.arxiv_1604_01936.autSubOneBlockGL`:
  block-diagonal matrices `blockDiag(T, β, 1)` for `Aut(X_{n-1})`.
- `Papers.arxiv_1604_01936.autGeneralBlockMat`, `Papers.arxiv_1604_01936.autGeneralBlockGL`:
  general block matrices `[[T, aᵀ, 0], [0, d, 0], [c, e, 1]]` for `Aut(X_s)` (`2 ≤ n`).
- `Papers.arxiv_1604_01936.gl_last_col_zero_of_hermitian_normalFormMatrix`,
  `Papers.arxiv_1604_01936.extract_mid_row_of_hermitian`:
  shared normalization and row-extraction lemmas for automorphisms preserving `W_s`.
-/

public section

namespace Papers.arxiv_1604_01936

open scoped Matrix

section BlockConstructors

/-- Block lower-triangular `(n + 1) × (n + 1)` matrix `[[T, 0], [u, 1]]` for `Aut(X_n)`. -/
def autTopBlockMat {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then T ⟨i, hi⟩ ⟨j, hj⟩ else 0)
    else if hj : (j : ℕ) < n then u ⟨j, hj⟩ else 1

/-- Definitional unfolding of `autTopBlockMat`. -/
theorem autTopBlockMat_def {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    autTopBlockMat T u = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then T ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if hj : (j : ℕ) < n then u ⟨j, hj⟩ else 1 := by rfl

/-- Entry formula for `autTopBlockMat`. -/
@[simp, grind =]
theorem autTopBlockMat_apply {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (i j : Fin (n + 1)) :
    autTopBlockMat T u i j =
      if hi : (i : ℕ) < n then (if hj : (j : ℕ) < n then T ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if hj : (j : ℕ) < n then u ⟨j, hj⟩ else 1 := by rfl

/-- Top-left block of `autTopBlockMat`. -/
theorem autTopBlockMat_castSucc_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (i j : Fin n) :
    autTopBlockMat T u i.castSucc j.castSucc = T i j := by simp [autTopBlockMat_apply]

/-- Top-right entry of `autTopBlockMat`. -/
theorem autTopBlockMat_castSucc_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (i : Fin n) :
    autTopBlockMat T u i.castSucc (Fin.last n) = 0 := by simp [autTopBlockMat_apply]

/-- Bottom-left entry of `autTopBlockMat`. -/
theorem autTopBlockMat_last_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) (j : Fin n) :
    autTopBlockMat T u (Fin.last n) j.castSucc = u j := by simp [autTopBlockMat_apply]

/-- Bottom-right entry of `autTopBlockMat`. -/
theorem autTopBlockMat_last_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    autTopBlockMat T u (Fin.last n) (Fin.last n) = 1 := by simp [autTopBlockMat_apply]

/-- Determinant of `autTopBlockMat T u` equals `T.det`. -/
@[simp]
theorem det_autTopBlockMat {R : Type*} [CommRing R] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) R) (u : Fin n → R) :
    (autTopBlockMat T u).det = T.det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have hsub : (autTopBlockMat T u).submatrix e e =
      Matrix.fromBlocks T 0 (Matrix.of fun _ j ↦ u j) (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext (i | i) (j | j) <;>
      simp [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.fin_one_eq_zero]
  rw [← Matrix.det_submatrix_equiv_self e (autTopBlockMat T u), hsub,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- `GL (Fin (n + 1)) k` constructor for `autTopBlockMat`. -/
def autTopBlockGL {k : Type*} [Field k] {n : ℕ}
    (T : GL (Fin n) k) (u : Fin n → k) : GL (Fin (n + 1)) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (autTopBlockMat (T : Matrix (Fin n) (Fin n) k) u)
    (by rw [det_autTopBlockMat]; exact T.det.ne_zero)

/-- Definitional unfolding of `autTopBlockGL`. -/
theorem autTopBlockGL_def {k : Type*} [Field k] {n : ℕ}
    (T : GL (Fin n) k) (u : Fin n → k) :
    autTopBlockGL T u = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (autTopBlockMat (T : Matrix (Fin n) (Fin n) k) u)
      (by rw [det_autTopBlockMat]; exact T.det.ne_zero) := by rfl

/-- Underlying matrix of `autTopBlockGL`. -/
@[simp]
theorem coe_autTopBlockGL {k : Type*} [Field k] {n : ℕ}
    (T : GL (Fin n) k) (u : Fin n → k) :
    (autTopBlockGL T u : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      autTopBlockMat (T : Matrix (Fin n) (Fin n) k) u := by rfl

/-- Entry formula for `autTopBlockGL`. -/
theorem autTopBlockGL_apply {k : Type*} [Field k] {n : ℕ}
    (T : GL (Fin n) k) (u : Fin n → k) (i j : Fin (n + 1)) :
    (autTopBlockGL T u : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j =
      autTopBlockMat (T : Matrix (Fin n) (Fin n) k) u i j := by rfl

/-- Block-diagonal `(n + 1) × (n + 1)` matrix `blockDiag(T, β, 1)` for `Aut(X_{n-1})`
(`1 ≤ n`). -/
def autSubOneBlockMat {R : Type*} [Zero R] [One R] {n : ℕ} (_hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < n - 1 then (if hj : (j : ℕ) < n - 1 then T ⟨i, hi⟩ ⟨j, hj⟩ else 0)
    else if (i : ℕ) = n - 1 then (if (j : ℕ) = n - 1 then β else 0)
    else if (j : ℕ) = n then 1 else 0

/-- Definitional unfolding of `autSubOneBlockMat`. -/
theorem autSubOneBlockMat_def {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    autSubOneBlockMat hn T β = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < n - 1 then (if hj : (j : ℕ) < n - 1 then T ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if (i : ℕ) = n - 1 then (if (j : ℕ) = n - 1 then β else 0)
      else if (j : ℕ) = n then 1 else 0 := by rfl

/-- Entry formula for `autSubOneBlockMat`. -/
@[simp, grind =]
theorem autSubOneBlockMat_apply {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) (i j : Fin (n + 1)) :
    autSubOneBlockMat hn T β i j =
      if hi : (i : ℕ) < n - 1 then (if hj : (j : ℕ) < n - 1 then T ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else if (i : ℕ) = n - 1 then (if (j : ℕ) = n - 1 then β else 0)
      else if (j : ℕ) = n then 1 else 0 := by rfl

/-- Determinant formula for an `(n + 1) × (n + 1)` matrix with last column `e_n` and
`(n - 1)`-th row supported at `(n - 1, n - 1)`. -/
theorem det_block_last_one_sub {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R)
    (a : Fin (n - 1) → R) (d : R)
    (hcol : ∀ i : Fin n, M i.castSucc (Fin.last n) = 0)
    (hlast : M (Fin.last n) (Fin.last n) = 1)
    (hTT : ∀ i j : Fin (n - 1), M ⟨i, by omega⟩ ⟨j, by omega⟩ = T i j)
    (hTa : ∀ i : Fin (n - 1), M ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = a i)
    (hzero : ∀ j : Fin (n - 1), M ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = 0)
    (hdd : M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = d) : M.det = T.det * d := by
  let e₂ : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let M₁ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ M i.castSucc j.castSucc
  let bot : Matrix (Fin 1) (Fin n) R := Matrix.of fun _ j ↦ M (Fin.last n) j.castSucc
  have hsub₂ : M.submatrix e₂ e₂ =
      Matrix.fromBlocks M₁ 0 bot (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext (i | i) (j | j)
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e₂,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.fin_one_eq_zero]
      exact Eq.trans (congrArg (M _) (Fin.ext (by simp))) (hcol i)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, bot, Matrix.of_apply, e₂,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.fin_one_eq_zero]
      exact congrArg (fun x ↦ M x _) (Fin.ext (by simp))
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, e₂,
        finSumFinEquiv_apply_right, Fin.fin_one_eq_zero]
      exact Eq.trans (congrArg₂ M (Fin.ext (by simp)) (Fin.ext (by simp))) hlast
  let e₁ : Fin (n - 1) ⊕ Fin 1 ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have hsub₁ : M₁.submatrix e₁ e₁ =
      Matrix.fromBlocks T (Matrix.of fun i _ ↦ a i) 0 (Matrix.of fun (_ _ : Fin 1) ↦ d) := by
    ext (i | i) (j | j) <;>
      simp only [Matrix.submatrix_apply, M₁, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.of_apply]
    · exact Eq.trans (congrArg₂ M (Fin.ext (by simp [e₁])) (Fin.ext (by simp [e₁]))) (hTT i j)
    · exact Eq.trans (congrArg₂ M (Fin.ext (by simp [e₁])) (Fin.ext (by simp [e₁]))) (hTa i)
    · exact Eq.trans (congrArg₂ M (Fin.ext (by simp [e₁])) (Fin.ext (by simp [e₁]))) (hzero j)
    · exact Eq.trans (congrArg₂ M (Fin.ext (by simp [e₁])) (Fin.ext (by simp [e₁]))) hdd
  rw [← Matrix.det_submatrix_equiv_self e₂ M, hsub₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self e₁ M₁, hsub₁,
    Matrix.det_fromBlocks_zero₂₁]
  congr 1
  exact (Matrix.det_unique _).trans rfl

/-- Determinant of `autSubOneBlockMat hn T β` equals `T.det * β`. -/
@[simp]
theorem det_autSubOneBlockMat {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    (autSubOneBlockMat hn T β).det = T.det * β := by
  refine det_block_last_one_sub hn (autSubOneBlockMat hn T β) T 0 β ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; have := i.isLt
    simp only [autSubOneBlockMat_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | rfl | omega
  · simp only [autSubOneBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega
  · intro i j; simp only [autSubOneBlockMat_apply, i.isLt, j.isLt, ↓reduceDIte]
  · intro i
    simp only [autSubOneBlockMat_apply, i.isLt, ↓reduceDIte, lt_self_iff_false, Pi.zero_apply]
  · intro j; have := j.isLt; simp only [autSubOneBlockMat_apply]; split_ifs <;> first | rfl | omega
  · simp only [autSubOneBlockMat_apply]; split_ifs <;> first | rfl | omega

/-- `GL (Fin (n + 1)) k` constructor for `autSubOneBlockMat` (`1 ≤ n`). -/
def autSubOneBlockGL {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (T : GL (Fin (n - 1)) k) (β : kˣ) : GL (Fin (n + 1)) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (autSubOneBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) β.1)
    (by rw [det_autSubOneBlockMat]; exact mul_ne_zero T.det.ne_zero β.ne_zero)

/-- Definitional unfolding of `autSubOneBlockGL`. -/
theorem autSubOneBlockGL_def {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (T : GL (Fin (n - 1)) k) (β : kˣ) :
    autSubOneBlockGL hn T β = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (autSubOneBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) β.1)
      (by rw [det_autSubOneBlockMat]; exact mul_ne_zero T.det.ne_zero β.ne_zero) := by rfl

/-- Underlying matrix of `autSubOneBlockGL`. -/
@[simp]
theorem coe_autSubOneBlockGL {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (T : GL (Fin (n - 1)) k) (β : kˣ) :
    (autSubOneBlockGL hn T β : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      autSubOneBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) β.1 := by rfl

/-- Entry formula for `autSubOneBlockGL`. -/
theorem autSubOneBlockGL_apply {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (T : GL (Fin (n - 1)) k) (β : kˣ) (i j : Fin (n + 1)) :
    (autSubOneBlockGL hn T β : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j =
      autSubOneBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) β.1 i j := by rfl

/-- General `(n + 1) × (n + 1)` block matrix `[[T, aᵀ, 0], [0, d, 0], [c, e, 1]]` for `Aut(X_s)`
when `2 ≤ n` (`Thesis.tex:88-93`). -/
def autGeneralBlockMat {R : Type*} [Zero R] [One R] {n : ℕ} (_hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun (i j : Fin (n + 1)) ↦
    if hi : (i : ℕ) < n - 1 then
      if hj : (j : ℕ) < n - 1 then T ⟨i, hi⟩ ⟨j, hj⟩
      else if (j : ℕ) = n - 1 then a ⟨i, hi⟩ else 0
    else if (i : ℕ) = n - 1 then (if (j : ℕ) = n - 1 then d else 0)
    else if hj : (j : ℕ) < n - 1 then c ⟨j, hj⟩ else if (j : ℕ) = n - 1 then e else 1

/-- Definitional unfolding of `autGeneralBlockMat`. -/
theorem autGeneralBlockMat_def {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    autGeneralBlockMat hn T a c d e = Matrix.of fun (i j : Fin (n + 1)) ↦
      if hi : (i : ℕ) < n - 1 then
        if hj : (j : ℕ) < n - 1 then T ⟨i, hi⟩ ⟨j, hj⟩
        else if (j : ℕ) = n - 1 then a ⟨i, hi⟩ else 0
      else if (i : ℕ) = n - 1 then (if (j : ℕ) = n - 1 then d else 0)
      else if hj : (j : ℕ) < n - 1 then c ⟨j, hj⟩
      else if (j : ℕ) = n - 1 then e else 1 := by rfl

/-- Entry formula for `autGeneralBlockMat`. -/
@[simp, grind =]
theorem autGeneralBlockMat_apply {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R)
    (i j : Fin (n + 1)) :
    autGeneralBlockMat hn T a c d e i j =
      if hi : (i : ℕ) < n - 1 then
        if hj : (j : ℕ) < n - 1 then T ⟨i, hi⟩ ⟨j, hj⟩
        else if (j : ℕ) = n - 1 then a ⟨i, hi⟩ else 0
      else if (i : ℕ) = n - 1 then (if (j : ℕ) = n - 1 then d else 0)
      else if hj : (j : ℕ) < n - 1 then c ⟨j, hj⟩
      else if (j : ℕ) = n - 1 then e else 1 := by rfl

/-- Bottom-right entry of `autGeneralBlockMat` is `1`. -/
theorem autGeneralBlockMat_last_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    autGeneralBlockMat hn T a c d e (Fin.last n) (Fin.last n) = 1 := by
  simp only [autGeneralBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- `(n - 1, n - 1)` entry of `autGeneralBlockMat` is `d`. -/
theorem autGeneralBlockMat_sub_last_sub_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    autGeneralBlockMat hn T a c d e ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = d := by
  simp only [autGeneralBlockMat_apply]; split_ifs <;> first | rfl | omega

/-- Determinant of `autGeneralBlockMat hn T a c d e` equals `T.det * d`. -/
@[simp]
theorem det_autGeneralBlockMat {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    (autGeneralBlockMat hn T a c d e).det = T.det * d := by
  refine det_block_last_one_sub (by omega) (autGeneralBlockMat hn T a c d e) T a d
    ?_ (autGeneralBlockMat_last_last hn T a c d e) ?_ ?_ ?_
    (autGeneralBlockMat_sub_last_sub_last hn T a c d e)
  · intro i; have := i.isLt
    simp only [autGeneralBlockMat_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | rfl | omega
  · intro i j; simp only [autGeneralBlockMat_apply, i.isLt, j.isLt, ↓reduceDIte]
  · intro i
    simp only [autGeneralBlockMat_apply, i.isLt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]
  · intro j; have := j.isLt
    simp only [autGeneralBlockMat_apply]; split_ifs <;> first | rfl | omega

/-- `GL (Fin (n + 1)) k` constructor for `autGeneralBlockMat` (`2 ≤ n`). -/
def autGeneralBlockGL {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e : k) :
    GL (Fin (n + 1)) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a c d.1 e)
    (by rw [det_autGeneralBlockMat]; exact mul_ne_zero T.det.ne_zero d.ne_zero)

/-- Definitional unfolding of `autGeneralBlockGL`. -/
theorem autGeneralBlockGL_def {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e : k) :
    autGeneralBlockGL hn T a c d e = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a c d.1 e)
      (by rw [det_autGeneralBlockMat]; exact mul_ne_zero T.det.ne_zero d.ne_zero) := by rfl

/-- Underlying matrix of `autGeneralBlockGL`. -/
@[simp]
theorem coe_autGeneralBlockGL {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e : k) :
    (autGeneralBlockGL hn T a c d e : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a c d.1 e := by rfl

/-- Entry formula for `autGeneralBlockGL`. -/
theorem autGeneralBlockGL_apply {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (T : GL (Fin (n - 1)) k) (a c : Fin (n - 1) → k) (d : kˣ) (e : k)
    (i j : Fin (n + 1)) :
    (autGeneralBlockGL hn T a c d e : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j =
      autGeneralBlockMat hn (T : Matrix (Fin (n - 1)) (Fin (n - 1)) k) a c d.1 e i j := by rfl

/-- Any two `autGeneralBlockMat` matrices representing the same element of `PGL` are equal
(`u = 1` from the `(n, n)`-entry `1`). -/
theorem autGeneralBlockMat_eq_of_mk_eq {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {T₁ T₂ : Matrix (Fin (n - 1)) (Fin (n - 1)) k} {a₁ c₁ a₂ c₂ : Fin (n - 1) → k}
    {d₁ e₁ d₂ e₂ : k}
    {h₁ : (autGeneralBlockMat hn T₁ a₁ c₁ d₁ e₁).det ≠ 0}
    {h₂ : (autGeneralBlockMat hn T₂ a₂ c₂ d₂ e₂).det ≠ 0}
    (hmk : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h₁) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h₂)) :
    autGeneralBlockMat hn T₁ a₁ c₁ d₁ e₁ = autGeneralBlockMat hn T₂ a₂ c₂ d₂ e₂ := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
  have hmat : autGeneralBlockMat hn T₁ a₁ c₁ d₁ e₁ *
      (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) u :
        Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
      autGeneralBlockMat hn T₂ a₂ c₂ d₂ e₂ :=
    congrArg (fun X : GL (Fin (n + 1)) k ↦ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) k)) hu
  have hlast := congrArg
    (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ M (Fin.last n) (Fin.last n)) hmat
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.mul_diagonal, autGeneralBlockMat_last_last, one_mul] at hlast
  have hu1 : u = 1 := Units.ext hlast
  subst hu1; simpa using hmat

end BlockConstructors

section NormalizationHelpers

private def split3Equiv {n : ℕ} (_hn : 1 ≤ n) : Fin (n - 1) ⊕ Unit ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim (fun i ↦ ⟨i, by omega⟩)
    (Sum.elim (fun _ ↦ ⟨n - 1, by omega⟩) (fun _ ↦ Fin.last n))
  invFun := fun i ↦
    if hi : (i : ℕ) < n - 1 then Sum.inl ⟨i, hi⟩
    else if (i : ℕ) = n - 1 then Sum.inr (Sum.inl ()) else Sum.inr (Sum.inr ())
  left_inv := fun x ↦ by
    rcases x with i | (⟨⟩ | ⟨⟩)
    · simp [i.isLt]
    · simp
    · simp [show ¬ n < n - 1 by omega, show n ≠ n - 1 by omega]
  right_inv := fun i ↦ by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact Fin.ext (by simp [h2])
    · have := i.isLt; exact Fin.ext (by simp; omega)

/-- Split a sum over `Fin (n + 1)` (`1 ≤ n`) into `Fin (n - 1)`, index `n - 1`, and `Fin.last n`. -/
theorem sum_fin_succ_split3 {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 1) → M) :
    (∑ x : Fin (n + 1), f x) =
      (∑ x : Fin (n - 1), f ⟨x, by omega⟩) + f ⟨n - 1, by omega⟩ + f (Fin.last n) := by
  rw [← Equiv.sum_comp (split3Equiv hn) f, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1; rw [Fintype.sum_unique, Fintype.sum_unique]; rfl

/-- Three-way case split on `i : Fin (n + 1)` (`1 ≤ n`): `< n - 1`, `= n - 1`, or `Fin.last n`. -/
theorem fin_split3_cases {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (∃ i₀ : Fin (n - 1), i = ⟨i₀, by omega⟩) ∨ i = ⟨n - 1, by omega⟩ ∨ i = Fin.last n := by
  by_cases hi1 : (i : ℕ) < n - 1
  · exact Or.inl ⟨⟨i, hi1⟩, Fin.ext rfl⟩
  · by_cases hi2 : (i : ℕ) = n - 1
    · exact Or.inr (Or.inl (Fin.ext hi2))
    · have := i.isLt; exact Or.inr (Or.inr (Fin.ext (by simp; omega)))

/-- Top-left block entry of `autSubOneBlockMat`. -/
theorem autSubOne_inl_inl {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) (i j : Fin (n - 1)) :
    autSubOneBlockMat hn T β ⟨i, by omega⟩ ⟨j, by omega⟩ = T i j := by
  simp only [autSubOneBlockMat_apply, i.isLt, j.isLt, ↓reduceDIte]

/-- Top-middle entry of `autSubOneBlockMat` is `0`. -/
theorem autSubOne_inl_mid {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) (i : Fin (n - 1)) :
    autSubOneBlockMat hn T β ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
  simp only [autSubOneBlockMat_apply, i.isLt, ↓reduceDIte, lt_self_iff_false]

/-- Top-right entry of `autSubOneBlockMat` is `0`. -/
theorem autSubOne_inl_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) (i : Fin (n - 1)) :
    autSubOneBlockMat hn T β ⟨i, by omega⟩ (Fin.last n) = 0 := by
  have := i.isLt
  simp only [autSubOneBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Middle-left entry of `autSubOneBlockMat` is `0`. -/
theorem autSubOne_mid_inl {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) (j : Fin (n - 1)) :
    autSubOneBlockMat hn T β ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = 0 := by
  have := j.isLt; simp only [autSubOneBlockMat_apply]; split_ifs <;> first | rfl | omega

/-- Middle-middle entry of `autSubOneBlockMat` is `β`. -/
theorem autSubOne_mid_mid {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    autSubOneBlockMat hn T β ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = β := by
  simp only [autSubOneBlockMat_apply]; split_ifs <;> first | rfl | omega

/-- Middle-right entry of `autSubOneBlockMat` is `0`. -/
theorem autSubOne_mid_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    autSubOneBlockMat hn T β ⟨n - 1, by omega⟩ (Fin.last n) = 0 := by
  simp only [autSubOneBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Bottom-left entry of `autSubOneBlockMat` is `0`. -/
theorem autSubOne_last_inl {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) (j : Fin (n - 1)) :
    autSubOneBlockMat hn T β (Fin.last n) ⟨j, by omega⟩ = 0 := by
  have := j.isLt
  simp only [autSubOneBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Bottom-middle entry of `autSubOneBlockMat` is `0`. -/
theorem autSubOne_last_mid {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    autSubOneBlockMat hn T β (Fin.last n) ⟨n - 1, by omega⟩ = 0 := by
  simp only [autSubOneBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Bottom-right entry of `autSubOneBlockMat` is `1`. -/
theorem autSubOne_last_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (β : R) :
    autSubOneBlockMat hn T β (Fin.last n) (Fin.last n) = 1 := by
  simp only [autSubOneBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Top-left block entry of `autGeneralBlockMat`. -/
theorem autGen_inl_inl {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R)
    (i j : Fin (n - 1)) :
    autGeneralBlockMat hn T a c d e ⟨i, by omega⟩ ⟨j, by omega⟩ = T i j := by
  simp only [autGeneralBlockMat_apply, i.isLt, j.isLt, ↓reduceDIte]

/-- Top-middle entry of `autGeneralBlockMat` is `a i`. -/
theorem autGen_inl_mid {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R)
    (i : Fin (n - 1)) :
    autGeneralBlockMat hn T a c d e ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = a i := by
  simp only [autGeneralBlockMat_apply, i.isLt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]

/-- Top-right entry of `autGeneralBlockMat` is `0`. -/
theorem autGen_inl_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R)
    (i : Fin (n - 1)) :
    autGeneralBlockMat hn T a c d e ⟨i, by omega⟩ (Fin.last n) = 0 := by
  have := i.isLt
  simp only [autGeneralBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Middle-left entry of `autGeneralBlockMat` is `0`. -/
theorem autGen_mid_inl {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R)
    (j : Fin (n - 1)) :
    autGeneralBlockMat hn T a c d e ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = 0 := by
  have := j.isLt; simp only [autGeneralBlockMat_apply]; split_ifs <;> first | rfl | omega

/-- Middle-right entry of `autGeneralBlockMat` is `0`. -/
theorem autGen_mid_last {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    autGeneralBlockMat hn T a c d e ⟨n - 1, by omega⟩ (Fin.last n) = 0 := by
  simp only [autGeneralBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Bottom-left entry of `autGeneralBlockMat` is `c j`. -/
theorem autGen_last_inl {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R)
    (j : Fin (n - 1)) :
    autGeneralBlockMat hn T a c d e (Fin.last n) ⟨j, by omega⟩ = c j := by
  have := j.isLt
  simp only [autGeneralBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Bottom-middle entry of `autGeneralBlockMat` is `e`. -/
theorem autGen_last_mid {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 2 ≤ n)
    (T : Matrix (Fin (n - 1)) (Fin (n - 1)) R) (a c : Fin (n - 1) → R) (d e : R) :
    autGeneralBlockMat hn T a c d e (Fin.last n) ⟨n - 1, by omega⟩ = e := by
  simp only [autGeneralBlockMat_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Top-left `(n - 1) × (n - 1)` submatrix of `W_s` equals `normalFormMatrix R (n - 2) s`. -/
theorem nf_inl_inl (R : Type*) [Zero R] [One R] {n s : ℕ} (hn : 2 ≤ n)
    (i j : Fin (n - 1)) :
    normalFormMatrix R n s ⟨i, by omega⟩ ⟨j, by omega⟩ =
      normalFormMatrix R (n - 2) s (finCongr (by omega) i) (finCongr (by omega) j) := by
  simp [normalFormMatrix_apply, Fin.ext_iff]

/-- Top-middle entries of `W_s` vanish. -/
theorem nf_inl_mid (R : Type*) [Zero R] [One R] {n s : ℕ} (i : Fin (n - 1)) :
    normalFormMatrix R n s ⟨i, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
  have := i.isLt
  simp only [normalFormMatrix_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega

/-- Row `n - 1` of `W_s` (`s ≤ n - 2`) has `1` only at column `n - 2`. -/
theorem nf_mid_inl (R : Type*) [Zero R] [One R] {n s : ℕ} (hs : s ≤ n - 2)
    (j : Fin (n - 1)) :
    normalFormMatrix R n s ⟨n - 1, by omega⟩ ⟨j, by omega⟩ =
      if (j : ℕ) = n - 2 then 1 else 0 := by
  have := j.isLt; simp only [normalFormMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Diagonal `(n - 1, n - 1)` entry of `W_s` (`1 ≤ n`, `s ≤ n - 1`) is `0`. -/
theorem nf_mid_mid (R : Type*) [Zero R] [One R] {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n - 1) :
    normalFormMatrix R n s ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
  simp only [normalFormMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Last row entries `< n - 1` of `W_s` (`s ≤ n - 1`) vanish. -/
theorem nf_last_inl (R : Type*) [Zero R] [One R] {n s : ℕ} (hs : s ≤ n - 1)
    (j : Fin (n - 1)) :
    normalFormMatrix R n s (Fin.last n) ⟨j, by omega⟩ = 0 := by
  have := j.isLt
  simp only [normalFormMatrix_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Entry `(n, n - 1)` of `W_s` (`1 ≤ n`, `s ≤ n - 1`) is `1`. -/
theorem nf_last_mid (R : Type*) [Zero R] [One R] {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n - 1) :
    normalFormMatrix R n s (Fin.last n) ⟨n - 1, by omega⟩ = 1 := by
  simp only [normalFormMatrix_apply, Fin.val_last]; split_ifs <;> first | rfl | omega

/-- Normalize `M ∈ GL (Fin (n + 1)) k` preserving `W_s` up to scalar so its last column is
`e_n`. -/
theorem gl_last_col_zero_of_hermitian_normalFormMatrix {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] {e : ℕ} (_he : 0 < e) {n s : ℕ} (hs : s ≤ n)
    (M : GL (Fin (n + 1)) k) (δ : kˣ)
    (hM : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * normalFormMatrix k n s *
      frobMatrix (p ^ e) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
        δ.1 • normalFormMatrix k n s) :
    ∃ (c : kˣ) (δ' : kˣ),
      let M₀ : GL (Fin (n + 1)) k := M * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹
      Matrix.ProjGenLinGroup.mk M₀ = Matrix.ProjGenLinGroup.mk M ∧
      (∀ i : Fin (n + 1), (i : ℕ) < n → (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i
        (Fin.last n) = 0) ∧
      (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n) (Fin.last n) = 1 ∧
      (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ * normalFormMatrix k n s *
        frobMatrix (p ^ e) (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
          δ'.1 • normalFormMatrix k n s := by
  have hq0 : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  have hM_col : normalFormMatrix k n s *ᵥ
      (fun i ↦ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i (Fin.last n) ^ (p ^ e)) = 0 := by
    have hmul : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ *ᵥ
        (normalFormMatrix k n s *ᵥ
          (fun i ↦ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i (Fin.last n) ^ (p ^ e))) = 0 := by
      ext i
      have hcol := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ A i (Fin.last n)) hM
      rw [Matrix.smul_apply, normalFormMatrix_last_col k hs i, smul_zero, Matrix.mul_assoc] at hcol
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        frobMatrix_apply, Finset.mul_sum] using hcol
    have hdet : ((M : Matrix (Fin (n + 1)) (Fin (n + 1)) k)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose]; exact M.det.ne_zero
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hM0 : ∀ i : Fin (n + 1), (i : ℕ) < n →
      (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i (Fin.last n) = 0 := fun i hi ↦
    pow_eq_zero_iff hq0 |>.mp ((normalFormMatrix_mulVec_eq_zero_iff hs _).mp hM_col i hi)
  have hM_last : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n) (Fin.last n) ≠ 0 := by
    intro h0
    apply M.det.ne_zero
    refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun i ↦ ?_
    by_cases hi : (i : ℕ) < n
    · exact hM0 i hi
    · have := i.isLt
      have hi' : i = Fin.last n := Fin.ext (by simp; omega)
      subst hi'; exact h0
  let c : kˣ := Units.mk0 _ hM_last
  let δ' : kˣ := c⁻¹ ^ (p ^ e + 1) * δ
  let M₀ : GL (Fin (n + 1)) k := M * Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹
  refine ⟨c, δ', (Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨c⁻¹, rfl⟩).symm, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_diagonal, hM0 i hi, zero_mul]
  · simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_diagonal]
    exact Units.mul_inv c
  · have hM₀_coe : (M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k) =
        c⁻¹.1 • (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
      ext i j
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [hM₀_coe, Matrix.transpose_smul, frobMatrix_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, hM, smul_smul]
    congr 1
    simp only [δ', Units.val_mul, Units.val_pow_eq_pow_val, pow_succ']
    ring

/-- Over an algebraically closed field `k`, for `1 < q`, there exists `d ∈ kˣ` with
`d ^ q ≠ d`. -/
theorem exists_not_pow_eq_self_of_isAlgClosed {k : Type*} [Field k] [IsAlgClosed k]
    {q : ℕ} (hq : 1 < q) : ∃ d : k, d ≠ 0 ∧ d ^ q ≠ d := by
  classical
  let P : Polynomial k := Polynomial.X ^ q - Polynomial.X
  have hP0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial k ↦ f.coeff q) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hc
    have hq1 : q ≠ 1 := hq.ne'; simp [hq1.symm] at hc
  let S : Finset k := insert 0 P.roots.toFinset
  let Q : Polynomial k := (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) + Polynomial.C 1
  have hdegQ : Q.degree ≠ 0 := by
    have hprod : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)).natDegree = S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ ↦ Polynomial.monic_X_sub_C a)]; simp
    have hnat : Q.natDegree = S.card := by
      rw [← hprod, show Q = (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) + Polynomial.C 1 from rfl,
        Polynomial.natDegree_add_C]
    have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
    exact Polynomial.degree_ne_of_natDegree_ne (by rw [hnat]; exact hcard.ne')
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root Q hdegQ
  have hprod_ne : (∏ a ∈ S, (d - a)) ≠ 0 := by
    have hev : (∏ a ∈ S, (d - a)) + 1 = 0 := by
      simpa [Q, Polynomial.IsRoot, Polynomial.eval_prod] using hd
    intro h0; rw [h0, zero_add] at hev; exact one_ne_zero hev
  have hd_notMem : d ∉ S := fun hmem ↦ hprod_ne (Finset.prod_eq_zero hmem (sub_self d))
  refine ⟨d, fun h ↦ hd_notMem (h ▸ Finset.mem_insert_self _ _), fun h ↦ ?_⟩
  apply hd_notMem (Finset.mem_insert_of_mem ?_)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]; simp [P, h]

/-- From the last row of `Mᵀ * W_s * M^(q) = δ' • W_s`, extract zeros on row `n - 1` and
`M_{n-1,n-1} ^ q = δ'`. -/
theorem extract_mid_row_of_hermitian {k : Type*} [Field k] {q n s : ℕ} (hq : 0 < q)
    (hn : 1 ≤ n) (hs : s ≤ n - 1) (Mmat : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (δ' : kˣ)
    (hM0 : ∀ i : Fin (n + 1), (i : ℕ) < n → Mmat i (Fin.last n) = 0)
    (hM_last : Mmat (Fin.last n) (Fin.last n) = 1)
    (hM' : Mmatᵀ * normalFormMatrix k n s * frobMatrix q Mmat = δ'.1 • normalFormMatrix k n s) :
    (∀ j : Fin (n - 1), Mmat ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = 0) ∧
    (Mmat ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ^ q = δ'.1) := by
  have hW_last_inl := fun j₀ : Fin (n - 1) ↦ nf_last_inl k hs j₀
  have hW_last_mid := nf_last_mid k hn hs
  have h1 : ∀ x : Fin (n - 1), Mmat ⟨x, by omega⟩ (Fin.last n) = 0 :=
    fun x ↦ hM0 _ (by simp; omega)
  have h2 : Mmat ⟨n - 1, by omega⟩ (Fin.last n) = 0 := hM0 _ (by simp; omega)
  have hMW_last_inl : ∀ j₀ : Fin (n - 1),
      (Mmatᵀ * normalFormMatrix k n s) (Fin.last n) ⟨j₀, by omega⟩ = 0 := fun j₀ ↦ by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, h1, h2, hW_last_inl, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
  have hMW_last_mid :
      (Mmatᵀ * normalFormMatrix k n s) (Fin.last n) ⟨n - 1, by omega⟩ = 1 := by
    rw [Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [Matrix.transpose_apply, h1, h2, hM_last, hW_last_mid, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, one_mul]
  have hMW_last_last :
      (Mmatᵀ * normalFormMatrix k n s) (Fin.last n) (Fin.last n) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [normalFormMatrix_last_col k (by omega), mul_zero]
  have hrow : ∀ j : Fin (n + 1),
      (δ'.1 • normalFormMatrix k n s) (Fin.last n) j = Mmat ⟨n - 1, by omega⟩ j ^ q := fun j ↦ by
    have hent := congrArg
      (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) k ↦ A (Fin.last n) j) hM'
    rw [← hent, Matrix.mul_apply, sum_fin_succ_split3 hn]
    simp only [hMW_last_inl, hMW_last_mid, hMW_last_last, frobMatrix_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, one_mul]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h := hrow ⟨j, by omega⟩
    rw [Matrix.smul_apply, smul_eq_mul, hW_last_inl j, mul_zero] at h
    exact (pow_eq_zero_iff hq.ne').mp h.symm
  · have h := hrow ⟨n - 1, by omega⟩
    rw [Matrix.smul_apply, smul_eq_mul, hW_last_mid, mul_one] at h
    exact h.symm

end NormalizationHelpers

end Papers.arxiv_1604_01936
