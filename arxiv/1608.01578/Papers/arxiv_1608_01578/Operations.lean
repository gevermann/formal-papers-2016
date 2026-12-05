module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Papers.arxiv_1608_01578.KroneckerAux

/-!
# Semi-Tensor Product and Semi-Tensor Addition of Matrices

This module formalizes positive-dimension real matrices `PosMatrix` (`𝓜`), fixed-ratio real
matrices `RatioMatrix μ` (`𝓜_μ`), right semi-tensor product `rightStp` (Definition 1(2)), and
left/right semi-tensor addition and subtraction (Definition 3, Equations (4)–(7),
Remark 4), built directly on `Matrix.kroneckerReindex` and `Matrix.semiTensor` from
`PaperLib.LinearAlgebra.SemiTensorProduct.Basic` (Definition 1(1), Equation (1)).

## Main declarations

* `Papers.arxiv_1608_01578.PosMatrix`: finite real matrix `A ∈ 𝓜_{m × n}` with `m, n ≥ 1`.
* `Papers.arxiv_1608_01578.RatioMatrix`: subspace `𝓜_μ` of `PosMatrix` with row-to-column ratio
  `m / n = μ : ℚ`, together with disjointness for `μ₁ ≠ μ₂` (`ratioMatrix_disjoint`).
* `Papers.arxiv_1608_01578.rightStp`, `Papers.arxiv_1608_01578.PosMatrix.leftStp`,
  `Papers.arxiv_1608_01578.PosMatrix.rightStp`: left and right semi-tensor products on matrices
  and `PosMatrix` (Definition 1, Equations (1)–(2)).
* `Papers.arxiv_1608_01578.leftSta`, `Papers.arxiv_1608_01578.leftSts`,
  `Papers.arxiv_1608_01578.rightSta`, `Papers.arxiv_1608_01578.rightSts`: left and right
  semi-tensor addition and subtraction (Definition 3, Equations (4)–(7)).
* `Papers.arxiv_1608_01578.RatioMatrix.leftSta`, `Papers.arxiv_1608_01578.RatioMatrix.leftStp`:
  closure of `𝓜_μ` under STA and of `(𝓜_{μ₁}, 𝓜_{μ₂}) → 𝓜_{μ₁ * μ₂}` under STP (Remark 4).

## Source correspondence

Corresponds to `basis.tex` (`arXiv:1608.01578v1`), Section 1.1
(Definition 1, Equations (1)–(2), Remark 2) and Section 1.2 (Equation (3),
Definition 3, Equations (4)–(7), Remark 4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1608_01578

open Matrix PaperLib.Matrix

section MatrixOperations
variable {R : Type*}

/-- Right semi-tensor product `A ⋊ B = (I_{t/n} ⊗ₗ A)(I_{t/p} ⊗ₗ B)` where `t = Nat.lcm n p`
(Definition 1(2), Equation (2)). -/
def rightStp [Semiring R] {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin ((Nat.lcm n p / n) * m)) (Fin ((Nat.lcm n p / p) * q)) R :=
  let t := Nat.lcm n p
  let A' : Matrix (Fin ((t / n) * m)) (Fin t) R :=
    (kroneckerReindex (1 : Matrix (Fin (t / n)) (Fin (t / n)) R) A).submatrix id
      (Fin.cast (Nat.div_mul_cancel (Nat.dvd_lcm_left n p)).symm)
  let B' : Matrix (Fin t) (Fin ((t / p) * q)) R :=
    (kroneckerReindex (1 : Matrix (Fin (t / p)) (Fin (t / p)) R) B).submatrix
      (Fin.cast (Nat.div_mul_cancel (Nat.dvd_lcm_right n p)).symm) id
  A' * B'

/-- Auxiliary column-dimension equality `n * (Nat.lcm m p / m) = q * (Nat.lcm m p / p)` when
`m * q = p * n` and `0 < m`. -/
theorem sta_cols_eq {m n p q : ℕ} (hm : 0 < m) (hrat : m * q = p * n) :
    n * (Nat.lcm m p / m) = q * (Nat.lcm m p / p) := by
  have h1 : m * (n * (Nat.lcm m p / m)) = n * Nat.lcm m p := by
    calc
      m * (n * (Nat.lcm m p / m)) = n * (m * (Nat.lcm m p / m)) := by ring
      _ = n * Nat.lcm m p := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)]
  have h2 : m * (q * (Nat.lcm m p / p)) = n * Nat.lcm m p := by
    calc
      m * (q * (Nat.lcm m p / p)) = (m * q) * (Nat.lcm m p / p) := by ring
      _ = (p * n) * (Nat.lcm m p / p) := by rw [hrat]
      _ = n * (p * (Nat.lcm m p / p)) := by ring
      _ = n * Nat.lcm m p := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right m p)]
  exact Nat.eq_of_mul_eq_mul_left hm (h1.trans h2.symm)

/-- Left semi-tensor addition `A ∔ B = (A ⊗ₗ I_{t/m}) + (B ⊗ₗ I_{t/p})` where `t = Nat.lcm m p`
(Definition 3(1), Equation (4)). -/
def leftSta [Semiring R] {m n p q : ℕ} (hm : 0 < m) (hrat : m * q = p * n)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (Nat.lcm m p)) (Fin (n * (Nat.lcm m p / m))) R :=
  let t := Nat.lcm m p
  let A' : Matrix (Fin t) (Fin (n * (t / m))) R :=
    (kroneckerReindex A (1 : Matrix (Fin (t / m)) (Fin (t / m)) R)).submatrix
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)).symm) id
  let B' : Matrix (Fin t) (Fin (n * (t / m))) R :=
    (kroneckerReindex B (1 : Matrix (Fin (t / p)) (Fin (t / p)) R)).submatrix
      (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right m p)).symm)
      (Fin.cast (sta_cols_eq hm hrat))
  A' + B'

/-- Entrywise formula for `leftSta hm hrat A B`. -/
theorem leftSta_apply [Semiring R] {m n p q : ℕ} (hm : 0 < m) (hrat : m * q = p * n)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
    (i : Fin (Nat.lcm m p)) (j : Fin (n * (Nat.lcm m p / m))) :
    leftSta hm hrat A B i j =
      kroneckerReindex A (1 : Matrix (Fin (Nat.lcm m p / m)) (Fin (Nat.lcm m p / m)) R)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left m p)).symm i) j +
      kroneckerReindex B (1 : Matrix (Fin (Nat.lcm m p / p)) (Fin (Nat.lcm m p / p)) R)
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right m p)).symm i)
        (Fin.cast (sta_cols_eq hm hrat) j) := rfl

/-- Left semi-tensor subtraction `A vdash B = A ∔ (-B)` (Definition 3(1), Equation (5)). -/
def leftSts [Ring R] {m n p q : ℕ} (hm : 0 < m) (hrat : m * q = p * n)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (Nat.lcm m p)) (Fin (n * (Nat.lcm m p / m))) R :=
  leftSta hm hrat A (-B)

/-- Right semi-tensor addition `A ⨥ B = (I_{t/m} ⊗ₗ A) + (I_{t/p} ⊗ₗ B)` where `t = Nat.lcm m p`
(Definition 3(2), Equation (6)). -/
def rightSta [Semiring R] {m n p q : ℕ} (hm : 0 < m) (hrat : m * q = p * n)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (Nat.lcm m p)) (Fin ((Nat.lcm m p / m) * n)) R :=
  let t := Nat.lcm m p
  let A' : Matrix (Fin t) (Fin ((t / m) * n)) R :=
    (kroneckerReindex (1 : Matrix (Fin (t / m)) (Fin (t / m)) R) A).submatrix
      (Fin.cast (Nat.div_mul_cancel (Nat.dvd_lcm_left m p)).symm) id
  let B' : Matrix (Fin t) (Fin ((t / m) * n)) R :=
    (kroneckerReindex (1 : Matrix (Fin (t / p)) (Fin (t / p)) R) B).submatrix
      (Fin.cast (Nat.div_mul_cancel (Nat.dvd_lcm_right m p)).symm)
      (Fin.cast (by
        dsimp only [t]
        rw [mul_comm _ n, mul_comm _ q]
        exact sta_cols_eq hm hrat))
  A' + B'

/-- Right semi-tensor subtraction `A ⊣ B = A ⨥ (-B)` (Definition 3(2), Equation (7)). -/
def rightSts [Ring R] {m n p q : ℕ} (hm : 0 < m) (hrat : m * q = p * n)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    Matrix (Fin (Nat.lcm m p)) (Fin ((Nat.lcm m p / m) * n)) R :=
  rightSta hm hrat A (-B)

end MatrixOperations

/-- A real matrix `A ∈ 𝓜_{m × n}` with positive row and column dimensions `m, n ≥ 1`
(Equation (3)). -/
@[ext]
structure PosMatrix where
  /-- Number of rows `m ≥ 1`. -/
  rows : ℕ
  /-- Number of columns `n ≥ 1`. -/
  cols : ℕ
  /-- Positivity of the row count. -/
  rows_pos : 0 < rows
  /-- Positivity of the column count. -/
  cols_pos : 0 < cols
  /-- Matrix entries in `ℝ`. -/
  val : Matrix (Fin rows) (Fin cols) ℝ

namespace PosMatrix

/-- Row-to-column ratio `m / n ∈ ℚ_+` of a positive-dimension matrix. -/
def ratio (A : PosMatrix) : ℚ :=
  (A.rows : ℚ) / (A.cols : ℚ)

/-- Definitional formula for `PosMatrix.ratio`. -/
theorem ratio_def (A : PosMatrix) : A.ratio = (A.rows : ℚ) / (A.cols : ℚ) := rfl

/-- The row-to-column ratio of any `PosMatrix` is strictly positive. -/
theorem ratio_pos (A : PosMatrix) : 0 < A.ratio :=
  div_pos (Nat.cast_pos.mpr A.rows_pos) (Nat.cast_pos.mpr A.cols_pos)

/-- Right-tensoring `A : PosMatrix` with the `s × s` identity matrix (`0 < s`). -/
def kronOne (A : PosMatrix) {s : ℕ} (hs : 0 < s) : PosMatrix where
  rows := A.rows * s
  cols := A.cols * s
  rows_pos := Nat.mul_pos A.rows_pos hs
  cols_pos := Nat.mul_pos A.cols_pos hs
  val := kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)

theorem kronOne_rows (A : PosMatrix) {s : ℕ} (hs : 0 < s) : (A.kronOne hs).rows = A.rows * s := rfl

theorem kronOne_cols (A : PosMatrix) {s : ℕ} (hs : 0 < s) : (A.kronOne hs).cols = A.cols * s := rfl

theorem kronOne_val (A : PosMatrix) {s : ℕ} (hs : 0 < s) :
    (A.kronOne hs).val = kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ) := rfl

/-- Left semi-tensor product on `PosMatrix` (Definition 1(1), Remark 2). -/
def leftStp (A B : PosMatrix) : PosMatrix where
  rows := A.rows * (Nat.lcm A.cols B.rows / A.cols)
  cols := B.cols * (Nat.lcm A.cols B.rows / B.rows)
  rows_pos := Nat.mul_pos A.rows_pos
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.cols_pos B.rows_pos)
      (Nat.dvd_lcm_left _ _)) A.cols_pos)
  cols_pos := Nat.mul_pos B.cols_pos
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.cols_pos B.rows_pos)
      (Nat.dvd_lcm_right _ _)) B.rows_pos)
  val := Matrix.semiTensor A.val B.val

theorem leftStp_rows (A B : PosMatrix) :
    (A.leftStp B).rows = A.rows * (Nat.lcm A.cols B.rows / A.cols) := rfl

theorem leftStp_cols (A B : PosMatrix) :
    (A.leftStp B).cols = B.cols * (Nat.lcm A.cols B.rows / B.rows) := rfl

theorem leftStp_val (A B : PosMatrix) :
    (A.leftStp B).val = Matrix.semiTensor A.val B.val := rfl

/-- Right semi-tensor product on `PosMatrix` (Definition 1(2)). -/
def rightStp (A B : PosMatrix) : PosMatrix where
  rows := (Nat.lcm A.cols B.rows / A.cols) * A.rows
  cols := (Nat.lcm A.cols B.rows / B.rows) * B.cols
  rows_pos := Nat.mul_pos
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.cols_pos B.rows_pos)
      (Nat.dvd_lcm_left _ _)) A.cols_pos) A.rows_pos
  cols_pos := Nat.mul_pos
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.cols_pos B.rows_pos)
      (Nat.dvd_lcm_right _ _)) B.rows_pos) B.cols_pos
  val := Papers.arxiv_1608_01578.rightStp A.val B.val

/-- Multiplicativity of row-to-column ratio under `PosMatrix.leftStp` (Remark 4(2)). -/
theorem leftStp_ratio (A B : PosMatrix) : (A.leftStp B).ratio = A.ratio * B.ratio := by
  dsimp [ratio, leftStp]
  have hn : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
  have hp : (B.rows : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt B.rows_pos)
  have hq : (B.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt B.cols_pos)
  have h1 : ((Nat.lcm A.cols B.rows / A.cols : ℕ) : ℚ) =
      (Nat.lcm A.cols B.rows : ℚ) / (A.cols : ℚ) := by
    rw [eq_div_iff hn]
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _))
  have h2 : ((Nat.lcm A.cols B.rows / B.rows : ℕ) : ℚ) =
      (Nat.lcm A.cols B.rows : ℚ) / (B.rows : ℚ) := by
    rw [eq_div_iff hp]
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _))
  have hlcm : (Nat.lcm A.cols B.rows : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lcm_pos A.cols_pos B.rows_pos))
  push_cast
  rw [h1, h2]
  field_simp [hn, hp, hq, hlcm]

end PosMatrix

/-- The subset `𝓜_μ = {M ∈ 𝓜_{m × n} | m, n ∈ ℤ_+, m / n = μ}` of positive-dimension real
matrices with fixed row-to-column ratio `μ` (Equation (3)). -/
@[ext]
structure RatioMatrix (μ : ℚ) where
  /-- Number of rows `m ≥ 1`. -/
  rows : ℕ
  /-- Number of columns `n ≥ 1`. -/
  cols : ℕ
  /-- Positivity of the row count. -/
  rows_pos : 0 < rows
  /-- Positivity of the column count. -/
  cols_pos : 0 < cols
  /-- Ratio condition `m / n = μ`. -/
  ratio_eq : (rows : ℚ) / (cols : ℚ) = μ
  /-- Matrix entries in `ℝ`. -/
  val : Matrix (Fin rows) (Fin cols) ℝ

namespace RatioMatrix

/-- Forgetful embedding `𝓜_μ ↪ 𝓜`. -/
def toPosMatrix {μ : ℚ} (A : RatioMatrix μ) : PosMatrix where
  rows := A.rows
  cols := A.cols
  rows_pos := A.rows_pos
  cols_pos := A.cols_pos
  val := A.val

theorem toPosMatrix_rows {μ : ℚ} (A : RatioMatrix μ) : A.toPosMatrix.rows = A.rows := rfl

theorem toPosMatrix_cols {μ : ℚ} (A : RatioMatrix μ) : A.toPosMatrix.cols = A.cols := rfl

theorem toPosMatrix_val {μ : ℚ} (A : RatioMatrix μ) : A.toPosMatrix.val = A.val := rfl

/-- The embedding `RatioMatrix μ → PosMatrix` is injective. -/
theorem toPosMatrix_injective {μ : ℚ} : Function.Injective (@toPosMatrix μ) := by
  intro A B h
  cases A; cases B
  simp only [toPosMatrix, PosMatrix.mk.injEq] at h
  rcases h with ⟨rfl, rfl, hval⟩
  simp only [heq_eq_eq] at hval
  subst hval
  rfl

/-- Partition disjointness: `𝓜_{μ₁} ∩ 𝓜_{μ₂} = ∅` whenever `μ₁ ≠ μ₂` (Equation (3)). -/
theorem ratioMatrix_disjoint {μ₁ μ₂ : ℚ} (hne : μ₁ ≠ μ₂)
    (A : RatioMatrix μ₁) (B : RatioMatrix μ₂) :
    A.toPosMatrix ≠ B.toPosMatrix := by
  intro h
  apply hne
  have h1 : A.toPosMatrix.ratio = μ₁ := A.ratio_eq
  have h2 : B.toPosMatrix.ratio = μ₂ := B.ratio_eq
  rw [← h1, ← h2, h]

/-- Cross-multiplication identity `A.rows * B.cols = B.rows * A.cols` for `A, B : RatioMatrix μ`. -/
theorem mul_cols_eq_rows_mul {μ : ℚ} (A B : RatioMatrix μ) :
    A.rows * B.cols = B.rows * A.cols := by
  have hA : (A.rows : ℚ) / (A.cols : ℚ) = μ := A.ratio_eq
  have hB : (B.rows : ℚ) / (B.cols : ℚ) = μ := B.ratio_eq
  have hAc : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
  have hBc : (B.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt B.cols_pos)
  have hq : (A.rows : ℚ) * (B.cols : ℚ) = (B.rows : ℚ) * (A.cols : ℚ) := by
    rw [div_eq_iff hAc] at hA
    rw [div_eq_iff hBc] at hB
    calc
      (A.rows : ℚ) * (B.cols : ℚ) = (μ * (A.cols : ℚ)) * (B.cols : ℚ) := by rw [hA]
      _ = (μ * (B.cols : ℚ)) * (A.cols : ℚ) := by ring
      _ = (B.rows : ℚ) * (A.cols : ℚ) := by rw [hB]
  exact_mod_cast hq

/-- Right-tensoring `A : RatioMatrix μ` with `I_s` (`0 < s`) stays in `𝓜_μ`. -/
def kronOne {μ : ℚ} (A : RatioMatrix μ) {s : ℕ} (hs : 0 < s) : RatioMatrix μ where
  rows := A.rows * s
  cols := A.cols * s
  rows_pos := Nat.mul_pos A.rows_pos hs
  cols_pos := Nat.mul_pos A.cols_pos hs
  ratio_eq := by
    have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
    push_cast
    rw [mul_div_mul_right _ _ hs', A.ratio_eq]
  val := kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ)

theorem kronOne_rows {μ : ℚ} (A : RatioMatrix μ) {s : ℕ} (hs : 0 < s) :
    (A.kronOne hs).rows = A.rows * s := rfl

theorem kronOne_cols {μ : ℚ} (A : RatioMatrix μ) {s : ℕ} (hs : 0 < s) :
    (A.kronOne hs).cols = A.cols * s := rfl

theorem kronOne_val {μ : ℚ} (A : RatioMatrix μ) {s : ℕ} (hs : 0 < s) :
    (A.kronOne hs).val = kroneckerReindex A.val (1 : Matrix (Fin s) (Fin s) ℝ) := rfl

/-- Negation `-A` in `𝓜_μ`. -/
def neg {μ : ℚ} (A : RatioMatrix μ) : RatioMatrix μ where
  rows := A.rows
  cols := A.cols
  rows_pos := A.rows_pos
  cols_pos := A.cols_pos
  ratio_eq := A.ratio_eq
  val := -A.val

theorem neg_rows {μ : ℚ} (A : RatioMatrix μ) : A.neg.rows = A.rows := rfl

theorem neg_cols {μ : ℚ} (A : RatioMatrix μ) : A.neg.cols = A.cols := rfl

theorem neg_val {μ : ℚ} (A : RatioMatrix μ) : A.neg.val = -A.val := rfl

/-- Scalar multiplication `c • A` in `𝓜_μ`. -/
def smul {μ : ℚ} (c : ℝ) (A : RatioMatrix μ) : RatioMatrix μ where
  rows := A.rows
  cols := A.cols
  rows_pos := A.rows_pos
  cols_pos := A.cols_pos
  ratio_eq := A.ratio_eq
  val := c • A.val

theorem smul_rows {μ : ℚ} (c : ℝ) (A : RatioMatrix μ) : (A.smul c).rows = A.rows := rfl

theorem smul_cols {μ : ℚ} (c : ℝ) (A : RatioMatrix μ) : (A.smul c).cols = A.cols := rfl

theorem smul_val {μ : ℚ} (c : ℝ) (A : RatioMatrix μ) : (A.smul c).val = c • A.val := rfl

/-- Left semi-tensor addition on `𝓜_μ` (Definition 3(1), Remark 4(1), (3)). -/
def leftSta {μ : ℚ} (A B : RatioMatrix μ) : RatioMatrix μ where
  rows := Nat.lcm A.rows B.rows
  cols := A.cols * (Nat.lcm A.rows B.rows / A.rows)
  rows_pos := Nat.lcm_pos A.rows_pos B.rows_pos
  cols_pos := Nat.mul_pos A.cols_pos
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.rows_pos B.rows_pos)
      (Nat.dvd_lcm_left _ _)) A.rows_pos)
  ratio_eq := by
    have hm : (A.rows : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.rows_pos)
    have hn : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
    have ht : (Nat.lcm A.rows B.rows : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lcm_pos A.rows_pos B.rows_pos))
    have hdiv : ((Nat.lcm A.rows B.rows / A.rows : ℕ) : ℚ) =
        (Nat.lcm A.rows B.rows : ℚ) / (A.rows : ℚ) := by
      rw [eq_div_iff hm]
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _))
    push_cast
    rw [hdiv]
    exact (by field_simp [hm, hn, ht] :
      (Nat.lcm A.rows B.rows : ℚ) / ((A.cols : ℚ) * ((Nat.lcm A.rows B.rows : ℚ) / (A.rows : ℚ))) =
        (A.rows : ℚ) / (A.cols : ℚ)).trans A.ratio_eq
  val := Papers.arxiv_1608_01578.leftSta A.rows_pos (mul_cols_eq_rows_mul A B)
    A.val B.val

theorem leftSta_rows {μ : ℚ} (A B : RatioMatrix μ) :
    (A.leftSta B).rows = Nat.lcm A.rows B.rows := rfl

theorem leftSta_cols {μ : ℚ} (A B : RatioMatrix μ) :
    (A.leftSta B).cols = A.cols * (Nat.lcm A.rows B.rows / A.rows) := rfl

theorem leftSta_val {μ : ℚ} (A B : RatioMatrix μ) :
    (A.leftSta B).val =
      Papers.arxiv_1608_01578.leftSta A.rows_pos (mul_cols_eq_rows_mul A B) A.val B.val := rfl

/-- Left semi-tensor subtraction on `𝓜_μ` (Definition 3(1), Equation (5)). -/
def leftSts {μ : ℚ} (A B : RatioMatrix μ) : RatioMatrix μ :=
  A.leftSta B.neg

theorem leftSts_rows {μ : ℚ} (A B : RatioMatrix μ) :
    (A.leftSts B).rows = Nat.lcm A.rows B.rows := rfl

theorem leftSts_cols {μ : ℚ} (A B : RatioMatrix μ) :
    (A.leftSts B).cols = A.cols * (Nat.lcm A.rows B.rows / A.rows) := rfl

theorem leftSts_val {μ : ℚ} (A B : RatioMatrix μ) :
    (A.leftSts B).val =
      Papers.arxiv_1608_01578.leftSta A.rows_pos (mul_cols_eq_rows_mul A B.neg)
        A.val B.neg.val := rfl

/-- Right semi-tensor addition on `𝓜_μ` (Definition 3(2), Remark 4(1)). -/
def rightSta {μ : ℚ} (A B : RatioMatrix μ) : RatioMatrix μ where
  rows := Nat.lcm A.rows B.rows
  cols := (Nat.lcm A.rows B.rows / A.rows) * A.cols
  rows_pos := Nat.lcm_pos A.rows_pos B.rows_pos
  cols_pos := Nat.mul_pos
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos A.rows_pos B.rows_pos)
      (Nat.dvd_lcm_left _ _)) A.rows_pos) A.cols_pos
  ratio_eq := by
    have hm : (A.rows : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.rows_pos)
    have hn : (A.cols : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt A.cols_pos)
    have ht : (Nat.lcm A.rows B.rows : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lcm_pos A.rows_pos B.rows_pos))
    have hdiv : ((Nat.lcm A.rows B.rows / A.rows : ℕ) : ℚ) =
        (Nat.lcm A.rows B.rows : ℚ) / (A.rows : ℚ) := by
      rw [eq_div_iff hm]
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _))
    push_cast
    rw [hdiv]
    exact (by field_simp [hm, hn, ht] :
      (Nat.lcm A.rows B.rows : ℚ) / (((Nat.lcm A.rows B.rows : ℚ) / (A.rows : ℚ)) * (A.cols : ℚ)) =
        (A.rows : ℚ) / (A.cols : ℚ)).trans A.ratio_eq
  val := Papers.arxiv_1608_01578.rightSta A.rows_pos (mul_cols_eq_rows_mul A B)
    A.val B.val

/-- Right semi-tensor subtraction on `𝓜_μ` (Definition 3(2), Equation (7)). -/
def rightSts {μ : ℚ} (A B : RatioMatrix μ) : RatioMatrix μ :=
  A.rightSta B.neg

/-- Left semi-tensor product `𝓜_{μ₁} → 𝓜_{μ₂} → 𝓜_{μ₁ * μ₂}` (Remark 4(2)). -/
def leftStp {μ₁ μ₂ : ℚ} (A : RatioMatrix μ₁) (B : RatioMatrix μ₂) : RatioMatrix (μ₁ * μ₂) where
  rows := (A.toPosMatrix.leftStp B.toPosMatrix).rows
  cols := (A.toPosMatrix.leftStp B.toPosMatrix).cols
  rows_pos := (A.toPosMatrix.leftStp B.toPosMatrix).rows_pos
  cols_pos := (A.toPosMatrix.leftStp B.toPosMatrix).cols_pos
  ratio_eq := by
    have hr := A.toPosMatrix.leftStp_ratio B.toPosMatrix
    exact hr.trans (by rw [show A.toPosMatrix.ratio = μ₁ from A.ratio_eq,
      show B.toPosMatrix.ratio = μ₂ from B.ratio_eq])
  val := (A.toPosMatrix.leftStp B.toPosMatrix).val

theorem leftStp_rows {μ₁ μ₂ : ℚ} (A : RatioMatrix μ₁) (B : RatioMatrix μ₂) :
    (A.leftStp B).rows = (A.toPosMatrix.leftStp B.toPosMatrix).rows := rfl

theorem leftStp_cols {μ₁ μ₂ : ℚ} (A : RatioMatrix μ₁) (B : RatioMatrix μ₂) :
    (A.leftStp B).cols = (A.toPosMatrix.leftStp B.toPosMatrix).cols := rfl

theorem leftStp_val {μ₁ μ₂ : ℚ} (A : RatioMatrix μ₁) (B : RatioMatrix μ₂) :
    (A.leftStp B).val = (A.toPosMatrix.leftStp B.toPosMatrix).val := rfl

end RatioMatrix

end Papers.arxiv_1608_01578
