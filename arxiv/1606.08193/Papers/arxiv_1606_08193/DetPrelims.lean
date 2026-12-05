module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Determinant and Kronecker Delta Preliminaries

Kronecker delta and elementary determinant identities over commutative rings, establishing the
foundational algebraic lemmas used in the proof of Chio pivotal condensation, its tree-indexed
generalization, and the matrix-tree theorem following Darij Grinberg, Karthik Karnik, and
Anya Zhang, *From Chio Pivotal Condensation to the Matrix-Tree theorem*
(`arXiv:1606.08193v2`, `kazh-gen.tex`, revised 2026-05-07).

## Main declarations

All declarations live in `namespace Papers.arxiv_1606_08193`:

- **Kronecker delta (`kroneckerDelta`)**:
  - `kroneckerDelta`, `kroneckerDelta_def`, `kroneckerDelta_self`, `kroneckerDelta_of_ne`,
    `kroneckerDelta_symm`, `map_kroneckerDelta`, `sum_kroneckerDelta`,
    `sum_kroneckerDelta_right`, `sum_kroneckerDelta_mul`, `sum_mul_kroneckerDelta`,
    `sum_kroneckerDelta_right_mul`, `sum_mul_kroneckerDelta_right`.
- **Adjugate kernel and last-column cofactor reduction**:
  - `det_smul_eq_zero_of_mulVec_eq_zero`, `det_smul_eq_zero_of_mul_eq_zero`.
  - `det_eq_last_mul_det_castSucc`.
- **Row-scaling and multilinear row-expansion identities**:
  - `det_mul_row_fn`.
  - `det_row_sum_mul_eq_sum`, `det_row_sum_mul_eq_sum_fixed_last_succ`.

## Source correspondence

Anchored to `kazh-gen.tex` (`arXiv:1606.08193v2`, revised 2026-05-07):

- Section 2.3, Definition 2.11 (Kronecker delta `δ_{i,j}`, lines 421–429):
  `kroneckerDelta`, `kroneckerDelta_def`, `kroneckerDelta_self`, `kroneckerDelta_of_ne`,
  `kroneckerDelta_symm`, `map_kroneckerDelta`, `sum_kroneckerDelta`,
  `sum_kroneckerDelta_right`, `sum_kroneckerDelta_mul`, `sum_mul_kroneckerDelta`,
  `sum_kroneckerDelta_right_mul`, `sum_mul_kroneckerDelta_right`.
- Section 3.1, Lemma 3.1 (lines 581–596; Appendix Section 4, lines 1808–1842):
  `det_row_sum_mul_eq_sum`.
- Core `(m + 1) × (m + 1)` version of Section 3.1, Lemma 3.2 (lines 604–641):
  `det_row_sum_mul_eq_sum_fixed_last_succ`.
- Section 3.4, Lemma 3.11 (lines 1145–1149):
  `det_smul_eq_zero_of_mulVec_eq_zero`, `det_smul_eq_zero_of_mul_eq_zero`.
- Core `(m + 1) × (m + 1)` version of Section 3.4, Lemma 3.12 (Equation (11), lines 1151–1161):
  `det_eq_last_mul_det_castSucc`.
- Section 3.5, Lemma 3.14 (lines 1329–1339; Appendix Section 4, lines 2043–2063):
  `det_mul_row_fn`.
-/

@[expose] public section

namespace Papers.arxiv_1606_08193

open Matrix

/-! ### Kronecker delta -/

/-- Definition 2.11: the Kronecker delta `δ_{i, j} ∈ K`, equal to `1` if `i = j` and `0`
otherwise. -/
def kroneckerDelta {α K : Type*} [DecidableEq α] [Zero K] [One K] (i j : α) : K :=
  if i = j then 1 else 0

/-- Definitional unfolding of `kroneckerDelta`. -/
theorem kroneckerDelta_def {α K : Type*} [DecidableEq α] [Zero K] [One K] (i j : α) :
    (kroneckerDelta i j : K) = if i = j then 1 else 0 :=
  rfl

/-- Evaluation of `kroneckerDelta` at equal indices. -/
@[simp, grind =]
theorem kroneckerDelta_self {α K : Type*} [DecidableEq α] [Zero K] [One K] (i : α) :
    (kroneckerDelta i i : K) = 1 := by
  simp [kroneckerDelta_def]

/-- Vanishing of `kroneckerDelta` at distinct indices. -/
@[simp, grind =]
theorem kroneckerDelta_of_ne {α K : Type*} [DecidableEq α] [Zero K] [One K] {i j : α}
    (h : i ≠ j) : (kroneckerDelta i j : K) = 0 :=
  ite_eq_right h

/-- Symmetry of `kroneckerDelta` in its two index arguments. -/
theorem kroneckerDelta_symm {α K : Type*} [DecidableEq α] [Zero K] [One K] (i j : α) :
    (kroneckerDelta i j : K) = kroneckerDelta j i := by
  simp only [kroneckerDelta_def, eq_comm]

/-- Preservation of `kroneckerDelta` under maps preserving `0` and `1`. -/
@[simp]
theorem map_kroneckerDelta {α K S F : Type*} [DecidableEq α] [Zero K] [One K] [Zero S] [One S]
    [FunLike F K S] [ZeroHomClass F K S] [OneHomClass F K S] (φ : F) (i j : α) :
    φ (kroneckerDelta i j : K) = kroneckerDelta i j := by
  by_cases h : i = j <;> simp [h]

/-- Summing `kroneckerDelta i k` over `k` yields `1`. -/
@[simp]
theorem sum_kroneckerDelta {α K : Type*} [DecidableEq α] [Fintype α]
    [AddCommMonoid K] [One K] (i : α) :
    (∑ k : α, (kroneckerDelta i k : K)) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Summing `kroneckerDelta k i` over `k` yields `1`. -/
@[simp]
theorem sum_kroneckerDelta_right {α K : Type*} [DecidableEq α] [Fintype α]
    [AddCommMonoid K] [One K] (i : α) :
    (∑ k : α, (kroneckerDelta k i : K)) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Summing a function weighted on the left by `kroneckerDelta i` selects `g i`. -/
@[simp]
theorem sum_kroneckerDelta_mul {α K : Type*} [DecidableEq α] [Fintype α]
    [NonAssocSemiring K] (i : α) (g : α → K) :
    (∑ k : α, kroneckerDelta i k * g k) = g i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Summing a function weighted on the right by `kroneckerDelta i` selects `g i`. -/
@[simp]
theorem sum_mul_kroneckerDelta {α K : Type*} [DecidableEq α] [Fintype α]
    [NonAssocSemiring K] (i : α) (g : α → K) :
    (∑ k : α, g k * kroneckerDelta i k) = g i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Summing a function weighted on the left by `kroneckerDelta · i` selects `g i`. -/
@[simp]
theorem sum_kroneckerDelta_right_mul {α K : Type*} [DecidableEq α] [Fintype α]
    [NonAssocSemiring K] (i : α) (g : α → K) :
    (∑ k : α, kroneckerDelta k i * g k) = g i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Summing a function weighted on the right by `kroneckerDelta · i` selects `g i`. -/
@[simp]
theorem sum_mul_kroneckerDelta_right {α K : Type*} [DecidableEq α] [Fintype α]
    [NonAssocSemiring K] (i : α) (g : α → K) :
    (∑ k : α, g k * kroneckerDelta k i) = g i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Adjugate kernel and last-column cofactor reduction -/

/-- Lemma 3.11 (vector form): if `A *ᵥ v = 0` for a square matrix `A` over a commutative ring and
a vector `v`, then `A.det • v = 0`. -/
theorem det_smul_eq_zero_of_mulVec_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (h : A *ᵥ v = 0) : A.det • v = 0 := by
  calc
    A.det • v = (A.det • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = (A.adjugate * A) *ᵥ v := by rw [Matrix.adjugate_mul]
    _ = A.adjugate *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h, Matrix.mulVec_zero]

/-- Lemma 3.11 (column-matrix form): if `A * v = 0` for a square matrix `A` over a commutative
ring and a column vector `v`, then `A.det • v = 0`. -/
theorem det_smul_eq_zero_of_mul_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (v : Matrix (Fin n) (Fin 1) K) (h : A * v = 0) :
    A.det • v = 0 := by
  calc
    A.det • v = (A.det • (1 : Matrix (Fin n) (Fin n) K)) * v := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    _ = (A.adjugate * A) * v := by rw [Matrix.adjugate_mul]
    _ = A.adjugate * (A * v) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h, Matrix.mul_zero]

/-- Core `(m + 1) × (m + 1)` form of Lemma 3.12: if all entries above the bottom-right corner in
the last column of an `(m + 1) × (m + 1)` matrix `A` over a commutative ring vanish, then `A.det`
equals `A (Fin.last m) (Fin.last m)` times the determinant of the leading `m × m` submatrix. -/
theorem det_eq_last_mul_det_castSucc {m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hcol : ∀ i : Fin m, A i.castSucc (Fin.last m) = 0) :
    A.det = A (Fin.last m) (Fin.last m) * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column A (Fin.last m), Fin.sum_univ_castSucc, Fin.succAbove_last]
  have hzero :
      (∑ i : Fin m,
        (-1 : K) ^ ((i.castSucc : ℕ) + (Fin.last m : ℕ)) * A i.castSucc (Fin.last m) *
          (A.submatrix i.castSucc.succAbove Fin.castSucc).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hcol i, mul_zero, zero_mul]
  have hpow : (-1 : K) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hzero, zero_add, hpow, one_mul]

/-! ### Row scaling and multilinear row-sum expansion -/

/-- Lemma 3.14: multiplying each row `i` of a square matrix `A` over a commutative ring by a
scalar `b i` multiplies the determinant by `∏ i, b i`. -/
theorem det_mul_row_fn {m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) :
    (Matrix.of fun i j ↦ b i * A i j).det = (∏ i : Fin m, b i) * A.det :=
  Matrix.det_mul_column b A

/-- Lemma 3.1: expanding the determinant of an `m × m` matrix over a commutative ring whose
`(i, j)`-entry is `∑ k : Fin n, b i k * d i j k` by multilinearity in the rows. -/
theorem det_row_sum_mul_eq_sum {m n : ℕ} {K : Type*} [CommRing K]
    (b : Fin m → Fin n → K) (d : Fin m → Fin m → Fin n → K) :
    (Matrix.of fun i j : Fin m ↦ ∑ k : Fin n, b i k * d i j k).det =
      ∑ f : Fin m → Fin n,
        (∏ i : Fin m, b i (f i)) * (Matrix.of fun i j : Fin m ↦ d i j (f i)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, ∑ k : Fin n, b i k * d i (σ i) k) =
        ∑ f : Fin m → Fin n, (∏ i : Fin m, b i (f i)) * (∏ i : Fin m, d i (σ i) (f i)) := by
    intro σ
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  calc
    ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ((∏ i : Fin m, b i (f i)) * ∏ i : Fin m, d i (σ i) (f i)) =
      ∑ σ : Equiv.Perm (Fin m),
        (∏ i : Fin m, b i (f i)) *
          (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin m, d i (σ i) (f i)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [mul_left_comm]
    _ = (∏ i : Fin m, b i (f i)) *
        ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin m, d i (σ i) (f i) :=
      (Finset.mul_sum _ _ _).symm
    _ = (∏ i : Fin m, b i (f i)) * (Matrix.of fun i j : Fin m ↦ d i j (f i)).det := by
      congr 1
      rw [← Matrix.det_transpose (Matrix.of fun i j : Fin m ↦ d i j (f i)), Matrix.det_apply']
      simp only [Matrix.transpose_apply, Matrix.of_apply]

/-- Core `(m + 1) × (m + 1)` form of Lemma 3.2: reindexing the row-sum determinant expansion over
maps `f : Fin (m + 1) → Fin (m + 1)` fixing `Fin.last m`. -/
theorem det_row_sum_mul_eq_sum_fixed_last_succ {m : ℕ} {K : Type*} [CommRing K]
    (b : Fin m → Fin (m + 1) → K) (d : Fin m → Fin m → Fin (m + 1) → K) :
    (Matrix.of fun i j : Fin m ↦ ∑ k : Fin (m + 1), b i k * d i j k).det =
      ∑ f ∈ Finset.univ.filter
          (fun f : Fin (m + 1) → Fin (m + 1) ↦ f (Fin.last m) = Fin.last m),
        (∏ i : Fin m, b i (f i.castSucc)) *
          (Matrix.of fun i j : Fin m ↦ d i j (f i.castSucc)).det := by
  rw [det_row_sum_mul_eq_sum]
  refine Finset.sum_bij (fun g _ ↦ Fin.snoc g (Fin.last m)) ?_ ?_ ?_ ?_
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, Fin.snoc_last, and_self]
  · intro g₁ _ g₂ _ h
    funext i
    have hi := congr($h i.castSucc)
    simpa only [Fin.snoc_castSucc] using hi
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨fun i ↦ f i.castSucc, Finset.mem_univ _, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, hf]
    · rw [Fin.snoc_castSucc]
  · intro g _
    simp only [Fin.snoc_castSucc]

end Papers.arxiv_1606_08193
