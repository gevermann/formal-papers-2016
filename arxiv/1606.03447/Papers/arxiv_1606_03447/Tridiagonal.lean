module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yilmaz, Tomohiro Sogabe, Emrullah
   Kirklar, "On Pfaffian and determinant of one type of skew centrosymmetric matrices",
   arXiv:1606.03447 (v1), https://arxiv.org/abs/1606.03447. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_1606_03447.Defs

import Mathlib.Tactic.Ring

/-!
# Section 3 Tridiagonal Matrices, $w_i$ Recurrence, and Determinant Formulas

Section 3 $2$-tridiagonal matrix $\mathcal{T}_k(a, b)$, tridiagonal block matrices
$H_m(a, b)$, $K_m(a, b)$, $N_m(a, b)$, $Q_m(a, b)$, second-order recurrence $w_i(a, b)$, and
El-Mikkawy-type determinant formulas for Fatih Yilmaz, Tomohiro Sogabe, and Emrullah Kirklar, *On
Pfaffian and determinant of one type of skew centrosymmetric matrices* (`arXiv:1606.03447v1`,
`main.tex`).

## Main declarations

- **Section 3 $2$-tridiagonal and tridiagonal matrices**:
  - `Papers.arxiv_1606_03447.twoTridiagT`: the $k \times k$ $2$-tridiagonal matrix
    $\mathcal{T}_k(a, b)$ with defining equation, entry evaluation, ring-homomorphism naturality,
    and symmetry (`transpose_twoTridiagT`).
  - `Papers.arxiv_1606_03447.tridiagH`, `Papers.arxiv_1606_03447.tridiagK`,
    `Papers.arxiv_1606_03447.tridiagN`, `Papers.arxiv_1606_03447.tridiagQ`: the $m \times m$
    tridiagonal matrices $H_m(a, b)$, $K_m(a, b)$, $N_m(a, b)$, and $Q_m(a, b)$, bridges to
    `Matrix.tridiagonalMatrix`, ring-homomorphism naturality, symmetry, reversal conjugation
    `tridiagQ_eq_submatrix_revPerm`, and `det_tridiagQ_eq_det_tridiagN`.
- **Second-order recurrence $w_i$**:
  - `Papers.arxiv_1606_03447.recW`: integer-indexed recurrence with $w_i = 0$ for $i < 0$,
    $w_0 = 1$, and $w_i = (-2 a^2 + b^2) w_{i - 1} - a^4 w_{i - 2}$ for $i \ge 1$, together with
    recurrence steps and ring-homomorphism preservation (`map_recW`).
- **Tridiagonal determinant formulas**:
  - `Papers.arxiv_1606_03447.det_tridiagH_eq_recW`,
    `Papers.arxiv_1606_03447.det_tridiagN_eq_recW`,
    `Papers.arxiv_1606_03447.det_tridiagQ_eq_recW`: closed-form determinant expressions for
    $H_m$, $N_m$ ($m \ge 1$), and $Q_m$ ($m \ge 1$) via `recW`.
  - `Papers.arxiv_1606_03447.det_tridiagK_one`, `Papers.arxiv_1606_03447.det_tridiagK_two`,
    `Papers.arxiv_1606_03447.det_tridiagK_eq_recW`: determinants of $K_1$, $K_2$, and $K_m$ for
    $m \ge 3$ in terms of `recW`.
  - `Papers.arxiv_1606_03447.erratum_sec3_det_tridiagK_two_ne_formula`: counterexample at
    $m = 2$, $(a, b) = (1, 1)$ over $\mathbb{Z}$ showing that the general formula for $\det(K_m)$
    requires $m \ge 3$.

## Source correspondence

- Section 3 (`main.tex`, lines 280–291): `twoTridiagT`, `twoTridiagT_def`, `twoTridiagT_apply`,
  `map_twoTridiagT`, `transpose_twoTridiagT`.
- Section 3, odd $k$ (`main.tex`, lines 300–319): `tridiagH`, `tridiagK`.
- Section 3, even $k$ (`main.tex`, lines 341–362, 377): `tridiagN`, `tridiagQ`,
  `tridiagQ_eq_submatrix_revPerm`, `det_tridiagQ_eq_det_tridiagN`.
- Section 3, recurrence $w_i$ (`main.tex`, lines 407–418): `recW`, `recW_of_lt_zero`, `recW_zero`,
  `recW_one`, `recW_rec`, `recW_def`, `recW_natCast_add_two`, `map_recW`.
- Section 3, tridiagonal determinant formulas (`main.tex`, lines 379–405):
  `det_tridiagH_eq_recW`, `det_tridiagN_eq_recW`, `det_tridiagQ_eq_recW`, `det_tridiagK_one`,
  `det_tridiagK_two`, `det_tridiagK_eq_recW`, `erratum_sec3_det_tridiagK_two_ne_formula`.

## Formalization notes

In Section 3 (`main.tex`, lines 402–403), the determinant formula for $K_{(k+1)/2}$ (odd $k$) is
stated unconditionally as
$\det(K_m) = (-a^2 + b^2)^2 w_{m - 2} - 2 a^4 (-a^2 + b^2) w_{m - 3} + a^8 w_{m - 4}$ with
$m = (k + 1) / 2$. That identity holds for all $m \ge 3$ (`det_tridiagK_eq_recW`, i.e., odd
$k \ge 5$), but fails for $k = 1$ ($m = 1$, where $\det(K_1) = -a^2 + b^2$ while the formula gives
$0$) and $k = 3$ ($m = 2$, where $\det(K_2) = (-a^2 + b^2)^2 - a^4$ while the formula gives
$(-a^2 + b^2)^2$). The theorem `erratum_sec3_det_tridiagK_two_ne_formula` records the explicit
counterexample $m = 2$, $(a, b) = (1, 1)$ over $\mathbb{Z}$, where $\det(K_2) = -1 \neq 0$.
-/

public section

namespace Papers.arxiv_1606_03447

open scoped Matrix

/-! ### Section 3: The $2$-Tridiagonal Matrix $\mathcal{T}_k$ -/

/-- The $k \times k$ $2$-tridiagonal matrix $\mathcal{T}_k(a, b)$ with boundary diagonal entries
$-a^2 + b^2$, interior diagonal entries $-2 a^2 + b^2$, and distance-$2$ off-diagonal entries
$a^2$. -/
def twoTridiagT {R : Type*} [Ring R] (k : ℕ) (a b : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦
    if i = j then
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = k then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
    else if (j : ℕ) = (i : ℕ) + 2 ∨ (i : ℕ) = (j : ℕ) + 2 then a ^ 2 else 0

/-- Definitional expansion of `twoTridiagT`. -/
theorem twoTridiagT_def {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    twoTridiagT k a b =
      Matrix.of fun i j : Fin k ↦
        if i = j then
          if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = k then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
        else if (j : ℕ) = (i : ℕ) + 2 ∨ (i : ℕ) = (j : ℕ) + 2 then a ^ 2 else 0 := by
  rfl

/-- Entrywise evaluation of `twoTridiagT`. -/
@[simp, grind =]
theorem twoTridiagT_apply {R : Type*} [Ring R] {k : ℕ} (a b : R) (i j : Fin k) :
    twoTridiagT k a b i j =
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = k then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
      else if (j : ℕ) = (i : ℕ) + 2 ∨ (i : ℕ) = (j : ℕ) + 2 then a ^ 2 else 0 := by
  rfl

/-- Ring homomorphisms preserve `twoTridiagT`. -/
@[simp]
theorem map_twoTridiagT {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) (a b : R) :
    (twoTridiagT k a b).map f = twoTridiagT k (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, twoTridiagT_apply]
  split_ifs <;> simp [map_ofNat]

/-- Every matrix `twoTridiagT k a b` is symmetric. -/
@[simp]
theorem transpose_twoTridiagT {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    (twoTridiagT k a b)ᵀ = twoTridiagT k a b := by
  ext i j
  simp only [Matrix.transpose_apply, twoTridiagT_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · have hji : i ≠ j := Ne.symm hij
    have h2 : ((i : ℕ) = (j : ℕ) + 2 ∨ (j : ℕ) = (i : ℕ) + 2) ↔
        ((j : ℕ) = (i : ℕ) + 2 ∨ (i : ℕ) = (j : ℕ) + 2) := or_comm
    simp [hij, hji, h2]

/-! ### Section 3: Tridiagonal Component Matrices $H_m, K_m, N_m, Q_m$ -/

private lemma of_diag_tridiag_eq_tridiagonalMatrix {R : Type*} [Zero R] (m : ℕ)
    (d : ℕ → R) (c : R) :
    (Matrix.of fun i j : Fin m ↦
      if i = j then d i
      else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then c
      else 0) =
      Matrix.tridiagonalMatrix (fun _ ↦ c) d (fun _ ↦ c) m := by
  ext i j
  rw [Matrix.of_apply, Matrix.tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte, hij']
    split_ifs <;> first | rfl | (exfalso; omega)

private lemma tridiagonalMatrix_congr_diag {R : Type*} [Zero R] {a c : ℕ → R}
    {b₁ b₂ : ℕ → R} {m : ℕ} (h : ∀ i : Fin m, b₁ i = b₂ i) :
    Matrix.tridiagonalMatrix a b₁ c m = Matrix.tridiagonalMatrix a b₂ c m := by
  ext i j
  simp only [Matrix.tridiagonalMatrix_apply]
  split_ifs
  · exact h i
  · rfl
  · rfl
  · rfl

/-- The $m \times m$ Toeplitz tridiagonal matrix $H_m(a, b)$ with constant main diagonal
$-2 a^2 + b^2$ and constant sub/superdiagonals $a^2$. -/
def tridiagH {R : Type*} [Ring R] (m : ℕ) (a b : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i = j then -2 * a ^ 2 + b ^ 2
    else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
    else 0

/-- Definitional expansion of `tridiagH`. -/
theorem tridiagH_def {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagH m a b =
      Matrix.of fun i j : Fin m ↦
        if i = j then -2 * a ^ 2 + b ^ 2
        else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
        else 0 := by
  rfl

/-- Entrywise evaluation of `tridiagH`. -/
@[simp, grind =]
theorem tridiagH_apply {R : Type*} [Ring R] {m : ℕ} (a b : R) (i j : Fin m) :
    tridiagH m a b i j =
      if i = j then -2 * a ^ 2 + b ^ 2
      else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
      else 0 := by
  rfl

/-- Presentation of `tridiagH` as `Matrix.tridiagonalMatrix`. -/
theorem tridiagH_eq_tridiagonalMatrix {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagH m a b =
      Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) (fun _ ↦ -2 * a ^ 2 + b ^ 2)
        (fun _ ↦ a ^ 2) m :=
  of_diag_tridiag_eq_tridiagonalMatrix m (fun _ ↦ -2 * a ^ 2 + b ^ 2) (a ^ 2)

/-- Ring homomorphisms preserve `tridiagH`. -/
@[simp]
theorem map_tridiagH {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) (a b : R) :
    (tridiagH m a b).map f = tridiagH m (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, tridiagH_apply]
  split_ifs <;> simp [map_ofNat]

/-- Every matrix `tridiagH m a b` is symmetric. -/
@[simp]
theorem transpose_tridiagH {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (tridiagH m a b)ᵀ = tridiagH m a b := by
  rw [tridiagH_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_transpose]

/-- The $m \times m$ tridiagonal matrix $K_m(a, b)$ with boundary diagonal entries $-a^2 + b^2$
(indices $0$ and $m - 1$), interior diagonal entries $-2 a^2 + b^2$, and off-diagonal entries
$a^2$. -/
def tridiagK {R : Type*} [Ring R] (m : ℕ) (a b : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i = j then
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
    else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
    else 0

/-- Definitional expansion of `tridiagK`. -/
theorem tridiagK_def {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagK m a b =
      Matrix.of fun i j : Fin m ↦
        if i = j then
          if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
        else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
        else 0 := by
  rfl

/-- Entrywise evaluation of `tridiagK`. -/
@[simp, grind =]
theorem tridiagK_apply {R : Type*} [Ring R] {m : ℕ} (a b : R) (i j : Fin m) :
    tridiagK m a b i j =
      if i = j then
        if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
      else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
      else 0 := by
  rfl

/-- Presentation of `tridiagK` as `Matrix.tridiagonalMatrix`. -/
theorem tridiagK_eq_tridiagonalMatrix {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagK m a b =
      Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2)
        (fun i ↦ if i = 0 ∨ i + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2)
        (fun _ ↦ a ^ 2) m :=
  of_diag_tridiag_eq_tridiagonalMatrix m
    (fun i ↦ if i = 0 ∨ i + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2) (a ^ 2)

/-- Ring homomorphisms preserve `tridiagK`. -/
@[simp]
theorem map_tridiagK {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) (a b : R) :
    (tridiagK m a b).map f = tridiagK m (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, tridiagK_apply]
  split_ifs <;> simp [map_ofNat]

/-- Every matrix `tridiagK m a b` is symmetric. -/
@[simp]
theorem transpose_tridiagK {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (tridiagK m a b)ᵀ = tridiagK m a b := by
  rw [tridiagK_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_transpose]

/-- The $m \times m$ tridiagonal matrix $N_m(a, b)$ with last diagonal entry $-a^2 + b^2$,
remaining diagonal entries $-2 a^2 + b^2$, and off-diagonal entries $a^2$. -/
def tridiagN {R : Type*} [Ring R] (m : ℕ) (a b : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i = j then
      if (i : ℕ) + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
    else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
    else 0

/-- Definitional expansion of `tridiagN`. -/
theorem tridiagN_def {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagN m a b =
      Matrix.of fun i j : Fin m ↦
        if i = j then
          if (i : ℕ) + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
        else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
        else 0 := by
  rfl

/-- Entrywise evaluation of `tridiagN`. -/
@[simp, grind =]
theorem tridiagN_apply {R : Type*} [Ring R] {m : ℕ} (a b : R) (i j : Fin m) :
    tridiagN m a b i j =
      if i = j then
        if (i : ℕ) + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
      else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
      else 0 := by
  rfl

/-- Presentation of `tridiagN` as `Matrix.tridiagonalMatrix`. -/
theorem tridiagN_eq_tridiagonalMatrix {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagN m a b =
      Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2)
        (fun i ↦ if i + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2)
        (fun _ ↦ a ^ 2) m :=
  of_diag_tridiag_eq_tridiagonalMatrix m
    (fun i ↦ if i + 1 = m then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2) (a ^ 2)

/-- Ring homomorphisms preserve `tridiagN`. -/
@[simp]
theorem map_tridiagN {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) (a b : R) :
    (tridiagN m a b).map f = tridiagN m (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, tridiagN_apply]
  split_ifs <;> simp [map_ofNat]

/-- Every matrix `tridiagN m a b` is symmetric. -/
@[simp]
theorem transpose_tridiagN {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (tridiagN m a b)ᵀ = tridiagN m a b := by
  rw [tridiagN_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_transpose]

/-- The $m \times m$ tridiagonal matrix $Q_m(a, b)$ with first diagonal entry $-a^2 + b^2$,
remaining diagonal entries $-2 a^2 + b^2$, and off-diagonal entries $a^2$. -/
def tridiagQ {R : Type*} [Ring R] (m : ℕ) (a b : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i = j then
      if (i : ℕ) = 0 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
    else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
    else 0

/-- Definitional expansion of `tridiagQ`. -/
theorem tridiagQ_def {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagQ m a b =
      Matrix.of fun i j : Fin m ↦
        if i = j then
          if (i : ℕ) = 0 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
        else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
        else 0 := by
  rfl

/-- Entrywise evaluation of `tridiagQ`. -/
@[simp, grind =]
theorem tridiagQ_apply {R : Type*} [Ring R] {m : ℕ} (a b : R) (i j : Fin m) :
    tridiagQ m a b i j =
      if i = j then
        if (i : ℕ) = 0 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
      else if (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 then a ^ 2
      else 0 := by
  rfl

/-- Presentation of `tridiagQ` as `Matrix.tridiagonalMatrix`. -/
theorem tridiagQ_eq_tridiagonalMatrix {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagQ m a b =
      Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2)
        (fun i ↦ if i = 0 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2)
        (fun _ ↦ a ^ 2) m :=
  of_diag_tridiag_eq_tridiagonalMatrix m
    (fun i ↦ if i = 0 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2) (a ^ 2)

/-- Ring homomorphisms preserve `tridiagQ`. -/
@[simp]
theorem map_tridiagQ {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) (a b : R) :
    (tridiagQ m a b).map f = tridiagQ m (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, tridiagQ_apply]
  split_ifs <;> simp [map_ofNat]

/-- Every matrix `tridiagQ m a b` is symmetric. -/
@[simp]
theorem transpose_tridiagQ {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (tridiagQ m a b)ᵀ = tridiagQ m a b := by
  rw [tridiagQ_eq_tridiagonalMatrix, Matrix.tridiagonalMatrix_transpose]

/-- Index reversal conjugates `tridiagN m a b` to `tridiagQ m a b`. -/
theorem tridiagQ_eq_submatrix_revPerm {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    tridiagQ m a b = (tridiagN m a b).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp only [tridiagQ_apply, Matrix.submatrix_apply, Fin.revPerm_apply, tridiagN_apply,
    Fin.rev_inj]
  have hi : (i : ℕ) < m := i.isLt
  have hj : (j : ℕ) < m := j.isLt
  have hirev : (i.rev : ℕ) = m - ((i : ℕ) + 1) := Fin.val_rev i
  have hjrev : (j.rev : ℕ) = m - ((j : ℕ) + 1) := Fin.val_rev j
  have hdiag : ((i.rev : ℕ) + 1 = m) ↔ ((i : ℕ) = 0) := by omega
  have hoff :
      ((j.rev : ℕ) = (i.rev : ℕ) + 1 ∨ (i.rev : ℕ) = (j.rev : ℕ) + 1) ↔
        ((j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1) := by
    omega
  simp only [hdiag, hoff]

/-- Over any commutative ring, `tridiagQ m a b` and `tridiagN m a b` have equal determinants. -/
theorem det_tridiagQ_eq_det_tridiagN {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (tridiagQ m a b).det = (tridiagN m a b).det := by
  rw [tridiagQ_eq_submatrix_revPerm]
  exact Matrix.det_submatrix_equiv_self Fin.revPerm (tridiagN m a b)

/-! ### Section 3: Second-Order Recurrence $w_i$ -/

/-- Second-order integer-indexed recurrence $w_i(a, b)$ vanishing for $i < 0$, with $w_0 = 1$ and
$w_i = (-2 a^2 + b^2) w_{i - 1} - a^4 w_{i - 2}$ for $i \ge 1$. -/
def recW {R : Type*} [Ring R] (a b : R) : ℤ → R
  | Int.ofNat k =>
    (Nat.rec (motive := fun _ ↦ R × R) (0, 1)
      (fun _ s ↦ (s.2, (-2 * a ^ 2 + b ^ 2) * s.2 - a ^ 4 * s.1)) k).2
  | Int.negSucc _ => 0

/-- For every negative integer $n < 0$, `recW a b n = 0`. -/
theorem recW_of_lt_zero {R : Type*} [Ring R] (a b : R) {n : ℤ} (hn : n < 0) :
    recW a b n = 0 := by
  cases n with
  | ofNat k => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

@[simp, grind =]
lemma recW_neg_one {R : Type*} [Ring R] (a b : R) : recW a b (-1) = 0 := by rfl

@[simp, grind =]
lemma recW_zero {R : Type*} [Ring R] (a b : R) : recW a b 0 = 1 := by rfl

@[simp, grind =]
lemma recW_one {R : Type*} [Ring R] (a b : R) : recW a b 1 = -2 * a ^ 2 + b ^ 2 := by
  change (-2 * a ^ 2 + b ^ 2) * 1 - a ^ 4 * 0 = -2 * a ^ 2 + b ^ 2
  simp

/-- Second-order recurrence step for `recW` at every integer $n \ge 1$. -/
theorem recW_rec {R : Type*} [Ring R] (a b : R) {n : ℤ} (hn : 1 ≤ n) :
    recW a b n = (-2 * a ^ 2 + b ^ 2) * recW a b (n - 1) - a ^ 4 * recW a b (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  rcases k with _ | m
  · rw [show (((1 : ℕ) : ℤ) - 1) = 0 from rfl, show (((1 : ℕ) : ℤ) - 2) = -1 from rfl]
    rfl
  · have h1 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
    have h2 : (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) := by omega
    rw [h1, h2]
    rfl

/-- Piecewise characterization of `recW a b n` for all $n \in \mathbb{Z}$. -/
theorem recW_def {R : Type*} [Ring R] (a b : R) (n : ℤ) :
    recW a b n =
      if n < 0 then 0
      else if n = 0 then 1
      else (-2 * a ^ 2 + b ^ 2) * recW a b (n - 1) - a ^ 4 * recW a b (n - 2) := by
  split_ifs with hlt hzero
  · exact recW_of_lt_zero a b hlt
  · subst hzero
    exact recW_zero a b
  · exact recW_rec a b (by omega)

/-- Recurrence step for `recW` on natural-cast indices `k + 2`. -/
theorem recW_natCast_add_two {R : Type*} [Ring R] (a b : R) (k : ℕ) :
    recW a b ((k + 2 : ℕ) : ℤ) =
      (-2 * a ^ 2 + b ^ 2) * recW a b ((k + 1 : ℕ) : ℤ) - a ^ 4 * recW a b (k : ℤ) := by
  have h1 : (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
  have h2 : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by omega
  rw [recW_rec a b (by omega), h1, h2]

private lemma map_recW_nat {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : R) :
    ∀ k : ℕ, f (recW a b (k : ℤ)) = recW (f a) (f b) (k : ℤ)
  | 0 => by simp
  | 1 => by simp [map_ofNat]
  | k + 2 => by
    have ih0 := map_recW_nat f a b k
    have ih1 := map_recW_nat f a b (k + 1)
    rw [recW_natCast_add_two, recW_natCast_add_two, map_sub, map_mul, map_mul, ih1, ih0]
    simp [map_ofNat]

/-- Ring homomorphisms preserve `recW`. -/
theorem map_recW {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : R) (n : ℤ) :
    f (recW a b n) = recW (f a) (f b) n := by
  cases n with
  | negSucc _ => exact f.map_zero
  | ofNat k => exact map_recW_nat f a b k

/-! ### Section 3: Tridiagonal Determinant Formulas -/

/-- For every $m \in \mathbb{N}$, $\det(H_m(a, b)) = w_m(a, b)$ over any commutative ring. -/
theorem det_tridiagH_eq_recW {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (tridiagH m a b).det = recW a b (m : ℤ) := by
  rw [tridiagH_eq_tridiagonalMatrix]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (u := fun k ↦ recW a b (k : ℤ))
    ?_ ?_ fun k _ ↦ ?_
  · simp
  · intro _
    simp
  · rw [recW_natCast_add_two]
    ring

/-- For $m \ge 1$, $\det(N_m(a, b)) = (-a^2 + b^2) w_{m - 1}(a, b) - a^4 w_{m - 2}(a, b)$. -/
theorem det_tridiagN_eq_recW {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (a b : R) :
    (tridiagN m a b).det =
      (-a ^ 2 + b ^ 2) * recW a b ((m : ℤ) - 1) - a ^ 4 * recW a b ((m : ℤ) - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  cases n with
  | zero =>
    have h01 : (((1 : ℕ) : ℤ) - 1) = 0 := rfl
    have h02 : (((1 : ℕ) : ℤ) - 2) = -1 := rfl
    rw [Matrix.det_fin_one, tridiagN_apply, h01, h02]
    simp
  | succ k =>
    let d : ℕ → R := fun i ↦ if i + 1 = k + 2 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
    have hN : tridiagN (k + 2) a b =
        Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) d (fun _ ↦ a ^ 2) (k + 2) :=
      tridiagN_eq_tridiagonalMatrix (k + 2) a b
    have hH1 : Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) d (fun _ ↦ a ^ 2) (k + 1) =
        tridiagH (k + 1) a b := by
      rw [tridiagH_eq_tridiagonalMatrix]
      refine tridiagonalMatrix_congr_diag fun i ↦ ?_
      have hi : (i : ℕ) ≠ k + 1 := by omega
      simp [d, hi]
    have hH0 : Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) d (fun _ ↦ a ^ 2) k =
        tridiagH k a b := by
      rw [tridiagH_eq_tridiagonalMatrix]
      refine tridiagonalMatrix_congr_diag fun i ↦ ?_
      have hi : (i : ℕ) ≠ k + 1 := by omega
      simp [d, hi]
    have hd : d (k + 1) = -a ^ 2 + b ^ 2 := by simp [d]
    have hsub1 : (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
    have hsub2 : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by omega
    rw [hN, Matrix.det_tridiagonalMatrix_add_two, hd, hH1, hH0, det_tridiagH_eq_recW,
      det_tridiagH_eq_recW, hsub1, hsub2]
    ring

/-- For $m \ge 1$, $\det(Q_m(a, b)) = (-a^2 + b^2) w_{m - 1}(a, b) - a^4 w_{m - 2}(a, b)$. -/
theorem det_tridiagQ_eq_recW {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (a b : R) :
    (tridiagQ m a b).det =
      (-a ^ 2 + b ^ 2) * recW a b ((m : ℤ) - 1) - a ^ 4 * recW a b ((m : ℤ) - 2) := by
  rw [det_tridiagQ_eq_det_tridiagN, det_tridiagN_eq_recW hm]

/-- Determinant of the $1 \times 1$ matrix $K_1(a, b)$ is $-a^2 + b^2$. -/
theorem det_tridiagK_one {R : Type*} [CommRing R] (a b : R) :
    (tridiagK 1 a b).det = -a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_one, tridiagK_apply]
  simp

/-- Determinant of the $2 \times 2$ matrix $K_2(a, b)$ is $(-a^2 + b^2)^2 - a^4$. -/
theorem det_tridiagK_two {R : Type*} [CommRing R] (a b : R) :
    (tridiagK 2 a b).det = (-a ^ 2 + b ^ 2) ^ 2 - a ^ 4 := by
  rw [Matrix.det_fin_two, tridiagK_apply, tridiagK_apply, tridiagK_apply, tridiagK_apply]
  simp
  ring

/-- For every $m \ge 3$,
$\det(K_m(a, b)) = (-a^2 + b^2)^2 w_{m - 2}(a, b) - 2 a^4 (-a^2 + b^2) w_{m - 3}(a, b) +
a^8 w_{m - 4}(a, b)$. -/
theorem det_tridiagK_eq_recW {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m) (a b : R) :
    (tridiagK m a b).det =
      (-a ^ 2 + b ^ 2) ^ 2 * recW a b ((m : ℤ) - 2) -
        2 * a ^ 4 * (-a ^ 2 + b ^ 2) * recW a b ((m : ℤ) - 3) +
        a ^ 8 * recW a b ((m : ℤ) - 4) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 3 := ⟨m - 3, by omega⟩
  let d : ℕ → R := fun i ↦ if i = 0 ∨ i + 1 = n + 3 then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
  have hK : tridiagK (n + 3) a b =
      Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) d (fun _ ↦ a ^ 2) (n + 3) :=
    tridiagK_eq_tridiagonalMatrix (n + 3) a b
  have hQ2 : Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) d (fun _ ↦ a ^ 2) (n + 2) =
      tridiagQ (n + 2) a b := by
    rw [tridiagQ_eq_tridiagonalMatrix]
    refine tridiagonalMatrix_congr_diag fun i ↦ ?_
    have hi : (i : ℕ) ≠ n + 2 := by omega
    simp [d, hi]
  have hQ1 : Matrix.tridiagonalMatrix (fun _ ↦ a ^ 2) d (fun _ ↦ a ^ 2) (n + 1) =
      tridiagQ (n + 1) a b := by
    rw [tridiagQ_eq_tridiagonalMatrix]
    refine tridiagonalMatrix_congr_diag fun i ↦ ?_
    have hi : (i : ℕ) ≠ n + 2 := by omega
    simp [d, hi]
  have hd : d (n + 2) = -a ^ 2 + b ^ 2 := by simp [d]
  have hq2 := det_tridiagQ_eq_recW (by omega : 1 ≤ n + 2) a b
  have hq1 := det_tridiagQ_eq_recW (by omega : 1 ≤ n + 1) a b
  have hsub21 : (((n + 2 : ℕ) : ℤ) - 1) = (((n + 3 : ℕ) : ℤ) - 2) := by omega
  have hsub22 : (((n + 2 : ℕ) : ℤ) - 2) = (((n + 3 : ℕ) : ℤ) - 3) := by omega
  have hsub11 : (((n + 1 : ℕ) : ℤ) - 1) = (((n + 3 : ℕ) : ℤ) - 3) := by omega
  have hsub12 : (((n + 1 : ℕ) : ℤ) - 2) = (((n + 3 : ℕ) : ℤ) - 4) := by omega
  rw [hK, Matrix.det_tridiagonalMatrix_add_two, hd, hQ2, hQ1, hq2, hq1,
    hsub21, hsub22, hsub11, hsub12]
  ring

/-- Counterexample showing that the general formula for $\det(K_m(a, b))$ fails at $m = 2$ (odd
$k = 3$): at $(a, b) = (1, 1)$ over $\mathbb{Z}$, $\det(K_2(1, 1)) = -1$, whereas the printed
formula evaluates to $0$. -/
theorem erratum_sec3_det_tridiagK_two_ne_formula :
    (tridiagK 2 (1 : ℤ) 1).det = -1 ∧
      (-1 ^ 2 + 1 ^ 2 : ℤ) ^ 2 * recW (1 : ℤ) 1 0 -
        2 * (1 : ℤ) ^ 4 * (-1 ^ 2 + 1 ^ 2 : ℤ) * recW (1 : ℤ) 1 (-1) +
        (1 : ℤ) ^ 8 * recW (1 : ℤ) 1 (-2) = 0 ∧
      (-1 : ℤ) ≠ 0 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [det_tridiagK_two]
    norm_num
  · rw [recW_zero, recW_neg_one, recW_of_lt_zero _ _ (by omega)]
    norm_num

end Papers.arxiv_1606_03447
