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

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Skew-Centrosymmetric Block Carriers and Coupled Second-Order Recurrences

Core matrix predicates, $k \times k$ block generators $A_k, B_k$, $2k \times 2k$ block
skew-centrosymmetric matrices $\mathcal{F}_{2k}, \mathcal{G}_{2k}$, and coupled second-order
recurrences $f_n, g_n$ for Fatih Yilmaz, Tomohiro Sogabe, and Emrullah Kirklar, *On Pfaffian and
determinant of one type of skew centrosymmetric matrices* (`arXiv:1606.03447v1`, `main.tex`).

## Main declarations

- **Skew-centrosymmetric matrices (Section 1)**:
  - `Papers.arxiv_1606_03447.IsSkewCentrosymmetric`: predicate `-(J * M * J) = M` using
    `Matrix.reversal`, with entry-reversal and `J * M * J⁻¹` characterizations.
  - `Papers.arxiv_1606_03447.erratum_sec1_skewCentrosymmetric_formula`: counterexample to the
    printed relation $A = -A J A^{-1}$ on $\mathcal{F}_2(1, 1)$ over $\mathbb{Z}$.
- **Block matrices (Section 2, Definitions 1–2)**:
  - `Papers.arxiv_1606_03447.blockA`, `Papers.arxiv_1606_03447.blockB`: $n \times n$ blocks
    $A_n(a)$ and $B_n(b)$, their transposes, skew-centrosymmetry of $A_n(a)$, commutation of $A_k$
    with $B_k$, and $B_k ((-1)^k B_k) = -b^2 I_k$.
  - `Papers.arxiv_1606_03447.skewCentroF`, `Papers.arxiv_1606_03447.skewCentroG`: $2k \times 2k$
    block matrices $\mathcal{F}_{2k}(a, b)$ and $\mathcal{G}_{2k}(a, b)$ built via
    `Matrix.evenBlockMatrix`, with explicit entry evaluation, skew-symmetry, and
    skew-centrosymmetry.
- **Coupled second-order recurrences (Section 2, Definition 3)**:
  - `Papers.arxiv_1606_03447.recF`, `Papers.arxiv_1606_03447.recG`: integer-indexed coupled
    recurrences $f_n(a, b)$ and $g_n(a, b)$, sign symmetries, and ring-homomorphism preservation.

## Source correspondence

- Section 1 (`main.tex`, lines 91–94): `IsSkewCentrosymmetric`,
  `erratum_sec1_skewCentrosymmetric_formula`.
- Section 2, Definition 1 (`main.tex`, lines 104–122): `blockA`, `blockB`.
- Section 2, Definition 2 (`main.tex`, lines 124–139): `skewCentroF`, `skewCentroG`.
- Section 2, Definition 3 (`main.tex`, lines 162–168, 178): `recF`, `recG`.

## Formalization notes

In Section 1 (`main.tex`, line 93), the inline formula defining a skew-centrosymmetric matrix is
printed as $A = -A J A^{-1}$ instead of $A = -J A J^{-1}$ (equivalently $-(J A J) = A$). The
theorem `Papers.arxiv_1606_03447.erratum_sec1_skewCentrosymmetric_formula` shows that
$M = \mathcal{F}_2(1, 1)$ over $\mathbb{Z}$ is invertible and skew-centrosymmetric under
$-(J M J) = M$, whereas $M \neq -(M J M^{-1})$.
-/

public section

namespace Papers.arxiv_1606_03447

open scoped Matrix

/-! ### Section 1: Skew-Centrosymmetric Matrices -/

/-- A square matrix $M$ is skew-centrosymmetric if $-(J M J) = M$, where $J = \mathrm{reversal}_n$
is the anti-diagonal reversal matrix. -/
def IsSkewCentrosymmetric {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  -(PaperLib.Matrix.reversal n R * M * PaperLib.Matrix.reversal n R) = M

lemma isSkewCentrosymmetric_def {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    IsSkewCentrosymmetric M ↔
      -(PaperLib.Matrix.reversal n R * M * PaperLib.Matrix.reversal n R) = M :=
  Iff.rfl

@[simp, grind =]
lemma isSkewCentrosymmetric_iff_apply_rev {R : Type*} [Ring R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    IsSkewCentrosymmetric M ↔ ∀ i j : Fin n, M i.rev j.rev = -M i j := by
  rw [isSkewCentrosymmetric_def, ← Matrix.ext_iff]
  simp only [Matrix.neg_apply, PaperLib.Matrix.mul_reversal_apply,
    PaperLib.Matrix.reversal_mul_apply, neg_eq_iff_eq_neg]

/-- Over a commutative ring, skew-centrosymmetry of $M$ is equivalent to $M = -(J M J^{-1})$. -/
theorem isSkewCentrosymmetric_iff_neg_mul_inv {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    IsSkewCentrosymmetric M ↔
      M = -(PaperLib.Matrix.reversal n R * M * (PaperLib.Matrix.reversal n R)⁻¹) := by
  have hinv : (PaperLib.Matrix.reversal n R)⁻¹ = PaperLib.Matrix.reversal n R :=
    Matrix.inv_eq_right_inv (PaperLib.Matrix.reversal_mul_self n R)
  rw [isSkewCentrosymmetric_def, hinv, eq_comm]

/-- A matrix is skew-centrosymmetric iff reversing rows and columns negates it. -/
theorem isSkewCentrosymmetric_iff_submatrix_rev {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    IsSkewCentrosymmetric M ↔ -(M.submatrix Fin.rev Fin.rev) = M := by
  rw [isSkewCentrosymmetric_def, PaperLib.Matrix.reversal_mul_mul_reversal]

/-! ### Section 2: Block Matrices $A_n, B_n, \mathcal{F}_{2k}, \mathcal{G}_{2k}$ -/

/-- The $n \times n$ skew-symmetric tridiagonal block matrix $A_n(a)$ with superdiagonal $a$ and
subdiagonal $-a$. -/
def blockA {R : Type*} [Ring R] (n : ℕ) (a : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) + 1 then a else if (i : ℕ) = (j : ℕ) + 1 then -a else 0

lemma blockA_def {R : Type*} [Ring R] (n : ℕ) (a : R) :
    blockA n a = Matrix.of fun i j : Fin n ↦
      if (j : ℕ) = (i : ℕ) + 1 then a else if (i : ℕ) = (j : ℕ) + 1 then -a else 0 := by
  rfl

@[simp, grind =]
lemma blockA_apply {R : Type*} [Ring R] {n : ℕ} (a : R) (i j : Fin n) :
    blockA n a i j =
      if (j : ℕ) = (i : ℕ) + 1 then a else if (i : ℕ) = (j : ℕ) + 1 then -a else 0 := by
  rfl

lemma blockA_apply_self {R : Type*} [Ring R] {n : ℕ} (a : R) (i : Fin n) :
    blockA n a i i = 0 := by
  simp

@[simp]
lemma transpose_blockA {R : Type*} [Ring R] {n : ℕ} (a : R) :
    (blockA n a)ᵀ = -blockA n a := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blockA_apply]
  split_ifs <;> try omega
  all_goals simp

/-- Conjugating `blockA` by `Matrix.reversal` negates it. -/
theorem reversal_mul_blockA_mul_reversal {R : Type*} [Ring R] (n : ℕ) (a : R) :
    PaperLib.Matrix.reversal n R * blockA n a * PaperLib.Matrix.reversal n R = -blockA n a := by
  ext i j
  rw [PaperLib.Matrix.mul_reversal_apply, PaperLib.Matrix.reversal_mul_apply, Matrix.neg_apply,
    blockA_apply, blockA_apply]
  simp only [Fin.val_rev]
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  split_ifs <;> try omega
  all_goals simp

/-- Every matrix `blockA n a` is skew-centrosymmetric. -/
theorem isSkewCentrosymmetric_blockA {R : Type*} [Ring R] (n : ℕ) (a : R) :
    IsSkewCentrosymmetric (blockA n a) := by
  rw [isSkewCentrosymmetric_def, reversal_mul_blockA_mul_reversal, neg_neg]

@[simp]
lemma map_blockA {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) (a : R) :
    (blockA n a).map f = blockA n (f a) := by
  ext i j
  simp only [Matrix.map_apply, blockA_apply]
  split_ifs <;> simp

private lemma eq_rev_iff_add_eq {n : ℕ} (i j : Fin n) :
    j = i.rev ↔ (i : ℕ) + (j : ℕ) + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  omega

/-- The $n \times n$ alternating anti-diagonal block matrix $B_n(b)$, with $0$-indexed entry
$(-1)^i b$ on the anti-diagonal $i + j + 1 = n$ and $0$ elsewhere. -/
def blockB {R : Type*} [Ring R] (n : ℕ) (b : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + (j : ℕ) + 1 = n then (-1 : R) ^ (i : ℕ) * b else 0

lemma blockB_def {R : Type*} [Ring R] (n : ℕ) (b : R) :
    blockB n b = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) + (j : ℕ) + 1 = n then (-1 : R) ^ (i : ℕ) * b else 0 := by
  rfl

@[simp, grind =]
lemma blockB_apply {R : Type*} [Ring R] {n : ℕ} (b : R) (i j : Fin n) :
    blockB n b i j = if (i : ℕ) + (j : ℕ) + 1 = n then (-1 : R) ^ (i : ℕ) * b else 0 := by
  rfl

/-- Characterization of `blockB` entries via `Fin.rev`. -/
lemma blockB_apply_eq_ite_rev {R : Type*} [Ring R] {n : ℕ} (b : R) (i j : Fin n) :
    blockB n b i j = if j = i.rev then (-1 : R) ^ (i : ℕ) * b else 0 := by
  simp only [blockB_apply, eq_rev_iff_add_eq]

/-- Equivalence of `blockB` with the $1$-indexed convention $(i + 1) + (j + 1) = n + 1$ and sign
$(-1)^{(i + 1) + 1} b$. -/
lemma blockB_apply_one_indexed {R : Type*} [Ring R] {n : ℕ} (b : R) (i j : Fin n) :
    blockB n b i j =
      if ((i : ℕ) + 1) + ((j : ℕ) + 1) = n + 1 then
        (-1 : R) ^ (((i : ℕ) + 1) + 1) * b
      else 0 := by
  have hcond : (((i : ℕ) + 1) + ((j : ℕ) + 1) = n + 1) ↔ ((i : ℕ) + (j : ℕ) + 1 = n) := by omega
  have hpow : (-1 : R) ^ (((i : ℕ) + 1) + 1) = (-1 : R) ^ (i : ℕ) := by
    rw [show ((i : ℕ) + 1) + 1 = (i : ℕ) + 2 by omega, pow_add, neg_one_sq, mul_one]
  simp only [blockB_apply, hcond, hpow]

@[simp]
lemma blockB_neg {R : Type*} [Ring R] (n : ℕ) (b : R) :
    blockB n (-b) = -blockB n b := by
  ext i j
  simp only [blockB_apply, Matrix.neg_apply, mul_neg]
  split_ifs <;> simp

/-- Multiplying a matrix on the right by `blockB` reverses column indices with alternating sign. -/
lemma mul_blockB_apply {R : Type*} [Ring R] {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) R) (b : R) (i : Fin m) (j : Fin k) :
    (M * blockB k b) i j = M i j.rev * ((-1 : R) ^ (j.rev : ℕ) * b) := by
  have hrev : ∀ x : Fin k, (j = x.rev) ↔ (x = j.rev) := fun x ↦ by rw [← Fin.rev_eq_iff, eq_comm]
  simp only [Matrix.mul_apply, blockB_apply_eq_ite_rev, hrev, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Multiplying a matrix on the left by `blockB` reverses row indices with alternating sign. -/
lemma blockB_mul_apply {R : Type*} [Ring R] {k m : ℕ}
    (b : R) (M : Matrix (Fin k) (Fin m) R) (i : Fin k) (j : Fin m) :
    (blockB k b * M) i j = ((-1 : R) ^ (i : ℕ) * b) * M i.rev j := by
  simp only [Matrix.mul_apply, blockB_apply_eq_ite_rev, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma neg_one_pow_add_odd {R : Type*} [Ring R] (p q : ℕ) (h : p = 2 * q + 1) :
    (-1 : R) ^ p = -1 := by
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- Transpose of $(-1)^k B_k(b)$ equals $-B_k(b)$ for every dimension $k$. -/
theorem transpose_smul_neg_one_pow_blockB {R : Type*} [Ring R] (k : ℕ) (b : R) :
    (((-1 : R) ^ k) • blockB k b)ᵀ = -blockB k b := by
  ext i j
  have hsymm : ((j : ℕ) + (i : ℕ) + 1 = k) ↔ ((i : ℕ) + (j : ℕ) + 1 = k) := by omega
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.neg_apply, blockB_apply,
    smul_eq_mul, hsymm]
  split_ifs with h
  · rw [← mul_assoc, ← pow_add]
    have hpow : (-1 : R) ^ (k + (j : ℕ)) = -((-1 : R) ^ (i : ℕ)) := by
      rw [show k + (j : ℕ) = (i : ℕ) + (2 * (j : ℕ) + 1) by omega, pow_add,
        neg_one_pow_add_odd _ (j : ℕ) rfl, mul_neg, mul_one]
    rw [hpow, neg_mul]
  · simp

/-- Transpose of `blockB k b` equals $-((-1)^k B_k(b))$ for every dimension $k$. -/
lemma transpose_blockB {R : Type*} [Ring R] (k : ℕ) (b : R) :
    (blockB k b)ᵀ = -(((-1 : R) ^ k) • blockB k b) := by
  rw [← Matrix.transpose_transpose (((-1 : R) ^ k) • blockB k b),
    transpose_smul_neg_one_pow_blockB, Matrix.transpose_neg, neg_neg]

/-- For nonempty size $k + 1$, the transpose of $B_{k+1}(b)$ is $(-1)^k B_{k+1}(b)$. -/
theorem transpose_blockB_succ {R : Type*} [Ring R] (k : ℕ) (b : R) :
    (blockB (k + 1) b)ᵀ = ((-1 : R) ^ k) • blockB (k + 1) b := by
  rw [transpose_blockB, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]

/-- Over a commutative ring, the blocks $A_k(a)$ and $B_k(b)$ commute for all $k \in \mathbb{N}$. -/
theorem commute_blockA_blockB {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    Commute (blockA k a) (blockB k b) := by
  rw [commute_iff_eq]
  ext i j
  rw [mul_blockB_apply, blockB_mul_apply, blockA_apply, blockA_apply]
  have hi : (i : ℕ) < k := i.isLt
  have hj : (j : ℕ) < k := j.isLt
  have hirev : (i.rev : ℕ) = k - ((i : ℕ) + 1) := Fin.val_rev i
  have hjrev : (j.rev : ℕ) = k - ((j : ℕ) + 1) := Fin.val_rev j
  by_cases h1 : (j.rev : ℕ) = (i : ℕ) + 1
  · have h1a : (j : ℕ) ≠ (i.rev : ℕ) + 1 := by omega
    have h1b : (i.rev : ℕ) = (j : ℕ) + 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h1a, ite_eq_left h1b, h1, pow_succ]
    ring
  · by_cases h2 : (i : ℕ) = (j.rev : ℕ) + 1
    · have h2a : (j : ℕ) = (i.rev : ℕ) + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2a, h2, pow_succ]
      ring
    · have h3 : (j : ℕ) ≠ (i.rev : ℕ) + 1 := by omega
      have h4 : (i.rev : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, zero_mul, mul_zero]

/-- Over a commutative ring, $A_k(a)$ commutes with $(-1)^k B_k(b)$ for all $k \in \mathbb{N}$. -/
theorem commute_blockA_smul_blockB {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    Commute (blockA k a) (((-1 : R) ^ k) • blockB k b) :=
  (commute_blockA_blockB k a b).smul_right ((-1 : R) ^ k)

/-- Product identity $B_k(b) \cdot ((-1)^k B_k(b)) = -b^2 I_k$ for all $k \in \mathbb{N}$. -/
theorem blockB_mul_smul_neg_one_pow_blockB {R : Type*} [CommRing R] (k : ℕ) (b : R) :
    blockB k b * (((-1 : R) ^ k) • blockB k b) =
      -(b ^ 2) • (1 : Matrix (Fin k) (Fin k) R) := by
  ext i j
  rw [blockB_mul_apply, Matrix.smul_apply, blockB_apply_eq_ite_rev, Fin.rev_rev,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hsum : (i : ℕ) + k + (i.rev : ℕ) = 2 * ((i : ℕ) + (i.rev : ℕ)) + 1 := by
      have := i.isLt
      have := Fin.val_rev i
      omega
    have hpow : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ k * (-1 : R) ^ (i.rev : ℕ) = -1 := by
      rw [← pow_add, ← pow_add]
      exact neg_one_pow_add_odd _ ((i : ℕ) + (i.rev : ℕ)) hsum
    calc
      ((-1 : R) ^ (i : ℕ) * b) * ((-1 : R) ^ k * ((-1 : R) ^ (i.rev : ℕ) * b))
          = ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ k * (-1 : R) ^ (i.rev : ℕ)) * b ^ 2 := by ring
      _ = -b ^ 2 := by rw [hpow, neg_one_mul]
  · simp [hij, Ne.symm hij]

@[simp]
lemma map_blockB {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ) (b : R) :
    (blockB n b).map f = blockB n (f b) := by
  ext i j
  simp only [Matrix.map_apply, blockB_apply]
  split_ifs <;> simp

private lemma evenBlockEquiv_symm_of_lt {k : ℕ} (x : Fin (2 * k)) (hx : (x : ℕ) < k) :
    (Matrix.evenBlockEquiv k).symm x = Sum.inl ⟨x, hx⟩ := by
  apply (Matrix.evenBlockEquiv k).injective
  ext
  simp

private lemma evenBlockEquiv_symm_of_ge {k : ℕ} (x : Fin (2 * k)) (hx : k ≤ (x : ℕ)) :
    (Matrix.evenBlockEquiv k).symm x = Sum.inr ⟨(x : ℕ) - k, by omega⟩ := by
  apply (Matrix.evenBlockEquiv k).injective
  ext
  simp
  omega

/-- The $2k \times 2k$ block skew-centrosymmetric matrix $\mathcal{F}_{2k}(a, b)$ built from blocks
$A_k(a)$ and $B_k(b)$ via `Matrix.evenBlockMatrix`. -/
def skewCentroF {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) R :=
  Matrix.evenBlockMatrix (blockA k a) (blockB k b) (((-1 : R) ^ k) • blockB k b) (blockA k a)

/-- The $2k \times 2k$ companion block skew-centrosymmetric matrix $\mathcal{G}_{2k}(a, b)$ built
from blocks $A_k(a)$ and $-B_k(b)$ via `Matrix.evenBlockMatrix`. -/
def skewCentroG {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) R :=
  Matrix.evenBlockMatrix (blockA k a) (-blockB k b) (((-1 : R) ^ (k + 1)) • blockB k b)
    (blockA k a)

lemma skewCentroF_def {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    skewCentroF k a b =
      Matrix.evenBlockMatrix (blockA k a) (blockB k b) (((-1 : R) ^ k) • blockB k b)
        (blockA k a) := by
  rfl

lemma skewCentroG_def {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    skewCentroG k a b =
      Matrix.evenBlockMatrix (blockA k a) (-blockB k b) (((-1 : R) ^ (k + 1)) • blockB k b)
        (blockA k a) := by
  rfl

/-- The companion matrix $\mathcal{G}_{2k}(a, b)$ equals $\mathcal{F}_{2k}(a, -b)$. -/
theorem skewCentroG_eq_skewCentroF_neg {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    skewCentroG k a b = skewCentroF k a (-b) := by
  rw [skewCentroG_def, skewCentroF_def, blockB_neg, smul_neg, pow_succ, mul_neg, mul_one, neg_smul]

@[simp, grind =] lemma skewCentroF_evenBlockEquiv_inl_inl {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroF k a b (Matrix.evenBlockEquiv k (Sum.inl i))
        (Matrix.evenBlockEquiv k (Sum.inl j)) = blockA k a i j := by
  simp [skewCentroF_def]

@[simp, grind =] lemma skewCentroF_evenBlockEquiv_inl_inr {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroF k a b (Matrix.evenBlockEquiv k (Sum.inl i))
        (Matrix.evenBlockEquiv k (Sum.inr j)) = blockB k b i j := by
  simp [skewCentroF_def]

@[simp, grind =] lemma skewCentroF_evenBlockEquiv_inr_inl {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroF k a b (Matrix.evenBlockEquiv k (Sum.inr i))
        (Matrix.evenBlockEquiv k (Sum.inl j)) = ((-1 : R) ^ k • blockB k b) i j := by
  simp [skewCentroF_def]

@[simp, grind =] lemma skewCentroF_evenBlockEquiv_inr_inr {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroF k a b (Matrix.evenBlockEquiv k (Sum.inr i))
        (Matrix.evenBlockEquiv k (Sum.inr j)) = blockA k a i j := by
  simp [skewCentroF_def]

@[simp, grind =] lemma skewCentroG_evenBlockEquiv_inl_inl {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroG k a b (Matrix.evenBlockEquiv k (Sum.inl i))
        (Matrix.evenBlockEquiv k (Sum.inl j)) = blockA k a i j := by
  simp [skewCentroG_def]

@[simp, grind =] lemma skewCentroG_evenBlockEquiv_inl_inr {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroG k a b (Matrix.evenBlockEquiv k (Sum.inl i))
        (Matrix.evenBlockEquiv k (Sum.inr j)) = -blockB k b i j := by
  simp [skewCentroG_def]

@[simp, grind =] lemma skewCentroG_evenBlockEquiv_inr_inl {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroG k a b (Matrix.evenBlockEquiv k (Sum.inr i))
        (Matrix.evenBlockEquiv k (Sum.inl j)) = ((-1 : R) ^ (k + 1) • blockB k b) i j := by
  simp [skewCentroG_def]

@[simp, grind =] lemma skewCentroG_evenBlockEquiv_inr_inr {R : Type*} [Ring R] {k : ℕ}
    (a b : R) (i j : Fin k) :
    skewCentroG k a b (Matrix.evenBlockEquiv k (Sum.inr i))
        (Matrix.evenBlockEquiv k (Sum.inr j)) = blockA k a i j := by
  simp [skewCentroG_def]

/-- Top-left $k \times k$ block evaluation of `skewCentroF` in `ℕ` coordinates. -/
lemma skewCentroF_apply_lt_lt {R : Type*} [Ring R] {k : ℕ} (a b : R)
    (i j : Fin (2 * k)) (hi : (i : ℕ) < k) (hj : (j : ℕ) < k) :
    skewCentroF k a b i j = blockA k a ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [skewCentroF_def, Matrix.evenBlockMatrix_def, Matrix.reindex_apply,
    evenBlockEquiv_symm_of_lt i hi, evenBlockEquiv_symm_of_lt j hj]

/-- Top-right $k \times k$ block evaluation of `skewCentroF` in `ℕ` coordinates. -/
lemma skewCentroF_apply_lt_ge {R : Type*} [Ring R] {k : ℕ} (a b : R)
    (i j : Fin (2 * k)) (hi : (i : ℕ) < k) (hj : k ≤ (j : ℕ)) :
    skewCentroF k a b i j = blockB k b ⟨i, hi⟩ ⟨(j : ℕ) - k, by omega⟩ := by
  simp [skewCentroF_def, Matrix.evenBlockMatrix_def, Matrix.reindex_apply,
    evenBlockEquiv_symm_of_lt i hi, evenBlockEquiv_symm_of_ge j hj]

/-- Bottom-left $k \times k$ block evaluation of `skewCentroF` in `ℕ` coordinates. -/
lemma skewCentroF_apply_ge_lt {R : Type*} [Ring R] {k : ℕ} (a b : R)
    (i j : Fin (2 * k)) (hi : k ≤ (i : ℕ)) (hj : (j : ℕ) < k) :
    skewCentroF k a b i j =
      ((-1 : R) ^ k • blockB k b) ⟨(i : ℕ) - k, by omega⟩ ⟨j, hj⟩ := by
  simp [skewCentroF_def, Matrix.evenBlockMatrix_def, Matrix.reindex_apply,
    evenBlockEquiv_symm_of_ge i hi, evenBlockEquiv_symm_of_lt j hj]

/-- Bottom-right $k \times k$ block evaluation of `skewCentroF` in `ℕ` coordinates. -/
lemma skewCentroF_apply_ge_ge {R : Type*} [Ring R] {k : ℕ} (a b : R)
    (i j : Fin (2 * k)) (hi : k ≤ (i : ℕ)) (hj : k ≤ (j : ℕ)) :
    skewCentroF k a b i j =
      blockA k a ⟨(i : ℕ) - k, by omega⟩ ⟨(j : ℕ) - k, by omega⟩ := by
  simp [skewCentroF_def, Matrix.evenBlockMatrix_def, Matrix.reindex_apply,
    evenBlockEquiv_symm_of_ge i hi, evenBlockEquiv_symm_of_ge j hj]

/-- Complete $0$-indexed coordinate formula for all entries of `skewCentroF k a b`. -/
theorem skewCentroF_apply_val {R : Type*} [Ring R] {k : ℕ} (a b : R) (i j : Fin (2 * k)) :
    skewCentroF k a b i j =
      if (i : ℕ) + (j : ℕ) + 1 = 2 * k then (-1 : R) ^ (i : ℕ) * b
      else if ((i : ℕ) < k ↔ (j : ℕ) < k) ∧ (j : ℕ) = (i : ℕ) + 1 then a
      else if ((i : ℕ) < k ↔ (j : ℕ) < k) ∧ (i : ℕ) = (j : ℕ) + 1 then -a
      else 0 := by
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
  · rw [skewCentroF_apply_lt_lt a b i j hi hj, blockA_apply]
    have hanti : (i : ℕ) + (j : ℕ) + 1 ≠ 2 * k := by omega
    simp [hi, hj, hanti]
  · rw [skewCentroF_apply_lt_ge a b i j hi (Nat.le_of_not_lt hj), blockB_apply]
    have hcond : ((i : ℕ) + ((j : ℕ) - k) + 1 = k) ↔ ((i : ℕ) + (j : ℕ) + 1 = 2 * k) := by omega
    simp [hi, hj, hcond]
  · have hle : k ≤ (i : ℕ) := Nat.le_of_not_lt hi
    rw [skewCentroF_apply_ge_lt a b i j hle hj, Matrix.smul_apply, blockB_apply, smul_eq_mul]
    have hcond : (((i : ℕ) - k) + (j : ℕ) + 1 = k) ↔ ((i : ℕ) + (j : ℕ) + 1 = 2 * k) := by omega
    have hpow : (-1 : R) ^ k * ((-1 : R) ^ ((i : ℕ) - k) * b) = (-1 : R) ^ (i : ℕ) * b := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    simp only [hi, hj, false_iff, not_true_eq_false, false_and, ↓reduceIte, hcond]
    split_ifs <;> simp [hpow]
  · have hle_i : k ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have hle_j : k ≤ (j : ℕ) := Nat.le_of_not_lt hj
    rw [skewCentroF_apply_ge_ge a b i j hle_i hle_j, blockA_apply]
    have hanti : (i : ℕ) + (j : ℕ) + 1 ≠ 2 * k := by omega
    have hj1 : ((j : ℕ) - k = ((i : ℕ) - k) + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by omega
    have hi1 : ((i : ℕ) - k = ((j : ℕ) - k) + 1) ↔ ((i : ℕ) = (j : ℕ) + 1) := by omega
    simp [hi, hj, hanti, hj1, hi1]

/-- Complete $0$-indexed coordinate formula for all entries of `skewCentroG k a b`. -/
theorem skewCentroG_apply_val {R : Type*} [Ring R] {k : ℕ} (a b : R) (i j : Fin (2 * k)) :
    skewCentroG k a b i j =
      if (i : ℕ) + (j : ℕ) + 1 = 2 * k then (-1 : R) ^ (i : ℕ) * (-b)
      else if ((i : ℕ) < k ↔ (j : ℕ) < k) ∧ (j : ℕ) = (i : ℕ) + 1 then a
      else if ((i : ℕ) < k ↔ (j : ℕ) < k) ∧ (i : ℕ) = (j : ℕ) + 1 then -a
      else 0 := by
  rw [skewCentroG_eq_skewCentroF_neg, skewCentroF_apply_val]

@[simp]
lemma transpose_skewCentroF {R : Type*} [Ring R] {k : ℕ} (a b : R) :
    (skewCentroF k a b)ᵀ = -skewCentroF k a b := by
  have hblk : (Matrix.fromBlocks (blockA k a) (blockB k b)
      (((-1 : R) ^ k) • blockB k b) (blockA k a))ᵀ =
      -Matrix.fromBlocks (blockA k a) (blockB k b)
        (((-1 : R) ^ k) • blockB k b) (blockA k a) := by
    rw [Matrix.fromBlocks_transpose, transpose_blockA, transpose_smul_neg_one_pow_blockB,
      transpose_blockB, ← Matrix.fromBlocks_neg]
  ext i j
  simpa [skewCentroF_def, Matrix.evenBlockMatrix_def, Matrix.reindex_apply] using
    congr_fun (congr_fun hblk ((Matrix.evenBlockEquiv k).symm i))
      ((Matrix.evenBlockEquiv k).symm j)

@[simp]
lemma skewCentroF_apply_self {R : Type*} [Ring R] {k : ℕ} (a b : R) (i : Fin (2 * k)) :
    skewCentroF k a b i i = 0 := by
  rw [skewCentroF_apply_val]
  have hanti : (i : ℕ) + (i : ℕ) + 1 ≠ 2 * k := by omega
  simp [hanti]

@[simp]
lemma transpose_skewCentroG {R : Type*} [Ring R] {k : ℕ} (a b : R) :
    (skewCentroG k a b)ᵀ = -skewCentroG k a b := by
  rw [skewCentroG_eq_skewCentroF_neg, transpose_skewCentroF]

@[simp]
lemma skewCentroG_apply_self {R : Type*} [Ring R] {k : ℕ} (a b : R) (i : Fin (2 * k)) :
    skewCentroG k a b i i = 0 := by
  rw [skewCentroG_eq_skewCentroF_neg, skewCentroF_apply_self]

/-- Every block matrix `skewCentroF k a b` is skew-centrosymmetric. -/
theorem isSkewCentrosymmetric_skewCentroF {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    IsSkewCentrosymmetric (skewCentroF k a b) := by
  rw [isSkewCentrosymmetric_iff_apply_rev]
  intro i j
  rw [skewCentroF_apply_val, skewCentroF_apply_val]
  have hi : (i : ℕ) < 2 * k := i.isLt
  have hj : (j : ℕ) < 2 * k := j.isLt
  have hirev : (i.rev : ℕ) = 2 * k - ((i : ℕ) + 1) := Fin.val_rev i
  have hjrev : (j.rev : ℕ) = 2 * k - ((j : ℕ) + 1) := Fin.val_rev j
  have hanti : ((i.rev : ℕ) + (j.rev : ℕ) + 1 = 2 * k) ↔ ((i : ℕ) + (j : ℕ) + 1 = 2 * k) := by
    omega
  have hblk : (((i.rev : ℕ) < k) ↔ ((j.rev : ℕ) < k)) ↔ (((i : ℕ) < k) ↔ ((j : ℕ) < k)) := by
    omega
  have hsup : ((j.rev : ℕ) = (i.rev : ℕ) + 1) ↔ ((i : ℕ) = (j : ℕ) + 1) := by omega
  have hsub : ((i.rev : ℕ) = (j.rev : ℕ) + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by omega
  simp only [hanti, hblk, hsup, hsub]
  by_cases h1 : (i : ℕ) + (j : ℕ) + 1 = 2 * k
  · simp only [h1, ↓reduceIte]
    have hrev_eq : (i.rev : ℕ) = (j : ℕ) := by omega
    have hpow : (-1 : R) ^ (j : ℕ) = -((-1 : R) ^ (i : ℕ)) := by
      have h1pow : (-1 : R) ^ ((i : ℕ) + (j : ℕ)) = -1 :=
        neg_one_pow_add_odd _ (k - 1) (by omega)
      calc
        (-1 : R) ^ (j : ℕ)
            = ((-1 : R) ^ 2) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ) := by rw [neg_one_sq, one_pow, one_mul]
        _ = (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) := by
              rw [← pow_mul, two_mul, pow_add, mul_assoc]
        _ = (-1 : R) ^ (i : ℕ) * (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by rw [pow_add]
        _ = -((-1 : R) ^ (i : ℕ)) := by rw [h1pow, mul_neg, mul_one]
    rw [hrev_eq, hpow, neg_mul]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> try omega
    all_goals simp

/-- Every companion block matrix `skewCentroG k a b` is skew-centrosymmetric. -/
theorem isSkewCentrosymmetric_skewCentroG {R : Type*} [Ring R] (k : ℕ) (a b : R) :
    IsSkewCentrosymmetric (skewCentroG k a b) := by
  rw [skewCentroG_eq_skewCentroF_neg]
  exact isSkewCentrosymmetric_skewCentroF k a (-b)

@[simp]
lemma map_skewCentroF {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) (a b : R) :
    (skewCentroF k a b).map f = skewCentroF k (f a) (f b) := by
  ext i j
  simp only [Matrix.map_apply, skewCentroF_apply_val]
  split_ifs <;> simp

@[simp]
lemma map_skewCentroG {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (k : ℕ) (a b : R) :
    (skewCentroG k a b).map f = skewCentroG k (f a) (f b) := by
  rw [skewCentroG_eq_skewCentroF_neg, map_skewCentroF, RingHom.map_neg,
    ← skewCentroG_eq_skewCentroF_neg]

/-- Counterexample to the literal formula $M = -(M J M^{-1})$ printed in Section 1: the matrix
$M = \mathcal{F}_2(1, 1)$ over $\mathbb{Z}$ is invertible and skew-centrosymmetric, yet
$M \neq -(M J M^{-1})$. -/
theorem erratum_sec1_skewCentrosymmetric_formula :
    let M := skewCentroF 1 (1 : ℤ) 1
    IsUnit M ∧ IsSkewCentrosymmetric M ∧ M ≠ -(M * PaperLib.Matrix.reversal 2 ℤ * M⁻¹) := by
  intro M
  have hmul : M * (-M) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, skewCentroF_apply_val]
  refine ⟨⟨⟨M, -M, hmul, by simpa [neg_mul_comm] using hmul⟩, rfl⟩,
    isSkewCentrosymmetric_skewCentroF 1 1 1, ?_⟩
  intro hEq
  have h10 := congr_fun (congr_fun hEq 1) 0
  rw [Matrix.inv_eq_right_inv hmul] at h10
  revert h10
  simp [M, Matrix.mul_apply, Fin.sum_univ_two, skewCentroF_apply_val,
    PaperLib.Matrix.reversal_apply]

/-! ### Section 2: Coupled Second-Order Recurrences $f_n$ and $g_n$ -/

/-- First coupled second-order recurrence sequence $f_n(a, b)$ over $\mathbb{Z}$, vanishing for
$n < 0$, with $f_0 = 1$, $f_1 = b$, and $f_n = b g_{n-1} + a^2 f_{n-2}$ for $n \ge 1$. -/
def recF {R : Type*} [Ring R] (a b : R) : ℤ → R
  | Int.ofNat k =>
    (Nat.rec (motive := fun _ ↦ (R × R) × (R × R)) ((0, 0), (1, 1))
      (fun _ s ↦ (s.2, (b * s.2.2 + a ^ 2 * s.1.1, -b * s.2.1 + a ^ 2 * s.1.2))) k).2.1
  | Int.negSucc _ => 0

/-- Second coupled second-order recurrence sequence $g_n(a, b)$ over $\mathbb{Z}$, vanishing for
$n < 0$, with $g_0 = 1$, $g_1 = -b$, and $g_n = -b f_{n-1} + a^2 g_{n-2}$ for $n \ge 1$. -/
def recG {R : Type*} [Ring R] (a b : R) : ℤ → R
  | Int.ofNat k =>
    (Nat.rec (motive := fun _ ↦ (R × R) × (R × R)) ((0, 0), (1, 1))
      (fun _ s ↦ (s.2, (b * s.2.2 + a ^ 2 * s.1.1, -b * s.2.1 + a ^ 2 * s.1.2))) k).2.2
  | Int.negSucc _ => 0

lemma recF_of_lt_zero {R : Type*} [Ring R] (a b : R) {n : ℤ} (hn : n < 0) :
    recF a b n = 0 := by
  cases n with
  | ofNat k => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

lemma recG_of_lt_zero {R : Type*} [Ring R] (a b : R) {n : ℤ} (hn : n < 0) :
    recG a b n = 0 := by
  cases n with
  | ofNat k => exact absurd hn (Int.not_lt.mpr (Int.natCast_nonneg k))
  | negSucc _ => rfl

@[simp, grind =] lemma recF_neg_one {R : Type*} [Ring R] (a b : R) : recF a b (-1) = 0 := by rfl
@[simp, grind =] lemma recF_zero {R : Type*} [Ring R] (a b : R) : recF a b 0 = 1 := by rfl

@[simp, grind =]
lemma recF_one {R : Type*} [Ring R] (a b : R) : recF a b 1 = b := by
  change b * 1 + a ^ 2 * 0 = b
  simp

@[simp, grind =] lemma recG_neg_one {R : Type*} [Ring R] (a b : R) : recG a b (-1) = 0 := by rfl
@[simp, grind =] lemma recG_zero {R : Type*} [Ring R] (a b : R) : recG a b 0 = 1 := by rfl

@[simp, grind =]
lemma recG_one {R : Type*} [Ring R] (a b : R) : recG a b 1 = -b := by
  change -b * 1 + a ^ 2 * 0 = -b
  simp

/-- Coupled recurrence step for `recF` at every integer $n \ge 1$. -/
theorem recF_rec {R : Type*} [Ring R] (a b : R) {n : ℤ} (hn : 1 ≤ n) :
    recF a b n = b * recG a b (n - 1) + a ^ 2 * recF a b (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  rcases k with _ | m
  · rw [show (((1 : ℕ) : ℤ) - 1) = 0 from rfl, show (((1 : ℕ) : ℤ) - 2) = -1 from rfl]; rfl
  · have h1 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
    have h2 : (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) := by omega
    rw [h1, h2]; rfl

/-- Coupled recurrence step for `recG` at every integer $n \ge 1$. -/
theorem recG_rec {R : Type*} [Ring R] (a b : R) {n : ℤ} (hn : 1 ≤ n) :
    recG a b n = -b * recF a b (n - 1) + a ^ 2 * recG a b (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  rcases k with _ | m
  · rw [show (((1 : ℕ) : ℤ) - 1) = 0 from rfl, show (((1 : ℕ) : ℤ) - 2) = -1 from rfl]; rfl
  · have h1 : (((m + 2 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by omega
    have h2 : (((m + 2 : ℕ) : ℤ) - 2) = (m : ℤ) := by omega
    rw [h1, h2]; rfl

lemma recF_def {R : Type*} [Ring R] (a b : R) (n : ℤ) :
    recF a b n =
      if n < 0 then 0
      else if n = 0 then 1
      else b * recG a b (n - 1) + a ^ 2 * recF a b (n - 2) := by
  split_ifs with hlt hzero
  · exact recF_of_lt_zero a b hlt
  · subst hzero; exact recF_zero a b
  · exact recF_rec a b (by omega)

lemma recG_def {R : Type*} [Ring R] (a b : R) (n : ℤ) :
    recG a b n =
      if n < 0 then 0
      else if n = 0 then 1
      else -b * recF a b (n - 1) + a ^ 2 * recG a b (n - 2) := by
  split_ifs with hlt hzero
  · exact recG_of_lt_zero a b hlt
  · subst hzero; exact recG_zero a b
  · exact recG_rec a b (by omega)

/-- Coupled recurrence step for `recF` on natural-cast indices `k + 2`. -/
theorem recF_natCast_add_two {R : Type*} [Ring R] (a b : R) (k : ℕ) :
    recF a b ((k + 2 : ℕ) : ℤ) =
      b * recG a b ((k + 1 : ℕ) : ℤ) + a ^ 2 * recF a b (k : ℤ) := by
  have h1 : (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
  have h2 : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by omega
  rw [recF_rec a b (by omega), h1, h2]

/-- Coupled recurrence step for `recG` on natural-cast indices `k + 2`. -/
theorem recG_natCast_add_two {R : Type*} [Ring R] (a b : R) (k : ℕ) :
    recG a b ((k + 2 : ℕ) : ℤ) =
      -b * recF a b ((k + 1 : ℕ) : ℤ) + a ^ 2 * recG a b (k : ℤ) := by
  have h1 : (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by omega
  have h2 : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by omega
  rw [recG_rec a b (by omega), h1, h2]

private lemma recG_and_recF_neg {R : Type*} [Ring R] (a b : R) :
    ∀ k : ℕ, recG a b (k : ℤ) = recF a (-b) (k : ℤ) ∧ recF a b (k : ℤ) = recG a (-b) (k : ℤ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    obtain ⟨ihG0, ihF0⟩ := recG_and_recF_neg a b k
    obtain ⟨ihG1, ihF1⟩ := recG_and_recF_neg a b (k + 1)
    exact ⟨by rw [recG_natCast_add_two, recF_natCast_add_two, ihF1, ihG0],
      by rw [recF_natCast_add_two, recG_natCast_add_two, ihG1, ihF0, neg_neg]⟩

/-- Symmetry relating the coupled recurrences: $g_n(a, b) = f_n(a, -b)$ for all $n$. -/
theorem recG_eq_recF_neg {R : Type*} [Ring R] (a b : R) (n : ℤ) :
    recG a b n = recF a (-b) n := by
  cases n with
  | negSucc _ => rfl
  | ofNat k => exact (recG_and_recF_neg a b k).1

private lemma recG_and_recF_sign {R : Type*} [CommRing R] (a b : R) :
    ∀ k : ℕ, recG a b (k : ℤ) = (-1 : R) ^ k * recF a b (k : ℤ) ∧
      recF a b (k : ℤ) = (-1 : R) ^ k * recG a b (k : ℤ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    obtain ⟨ihG0, ihF0⟩ := recG_and_recF_sign a b k
    obtain ⟨ihG1, ihF1⟩ := recG_and_recF_sign a b (k + 1)
    exact ⟨by rw [recG_natCast_add_two, recF_natCast_add_two, ihF1, ihG0, pow_succ, pow_succ]; ring,
      by rw [recF_natCast_add_two, recG_natCast_add_two, ihG1, ihF0, pow_succ, pow_succ]; ring⟩

/-- Sign relation $g_k(a, b) = (-1)^k f_k(a, b)$ for all $k \in \mathbb{N}$. -/
theorem recG_natCast_eq_neg_one_pow_mul_recF {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    recG a b (k : ℤ) = (-1 : R) ^ k * recF a b (k : ℤ) :=
  (recG_and_recF_sign a b k).1

private lemma map_recFG_nat {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : R) :
    ∀ k : ℕ, f (recF a b (k : ℤ)) = recF (f a) (f b) (k : ℤ) ∧
      f (recG a b (k : ℤ)) = recG (f a) (f b) (k : ℤ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    obtain ⟨ihF0, ihG0⟩ := map_recFG_nat f a b k
    obtain ⟨ihF1, ihG1⟩ := map_recFG_nat f a b (k + 1)
    refine ⟨?_, ?_⟩
    · rw [recF_natCast_add_two, recF_natCast_add_two, ← ihG1, ← ihF0]; simp
    · rw [recG_natCast_add_two, recG_natCast_add_two, ← ihF1, ← ihG0]; simp

/-- Ring homomorphisms preserve `recF`. -/
theorem map_recF {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : R) (n : ℤ) :
    f (recF a b n) = recF (f a) (f b) n := by
  cases n with
  | negSucc _ => exact f.map_zero
  | ofNat k => exact (map_recFG_nat f a b k).1

/-- Ring homomorphisms preserve `recG`. -/
theorem map_recG {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b : R) (n : ℤ) :
    f (recG a b n) = recG (f a) (f b) n := by
  cases n with
  | negSucc _ => exact f.map_zero
  | ofNat k => exact (map_recFG_nat f a b k).2

end Papers.arxiv_1606_03447
