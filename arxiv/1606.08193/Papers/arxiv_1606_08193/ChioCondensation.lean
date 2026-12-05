module

public import Papers.arxiv_1606_08193.MatrixWeights

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.Condensation

/-!
# Generalized and Classical Chio Pivotal Condensation

Formalizes the generalized Chio condensation matrix `genChioMatrix`, the generalized Chio
determinant theorem (Theorem 2.9, proved by invertible-entry reduction over fields and the method
of universal identities over `FractionRing (MvPolynomial (Fin n × Fin n) ℤ)`), the classical Chio
matrix `chioMatrix` and determinant identity (Theorem 2.1), `3 × 3` concrete examples (Examples
2.2 and 2.10), consistency with `TauCeti`'s `Matrix.mul_det_condensation_eq_pow_mul_det` under
index reversal, and the signed Leibniz permutation-sum identity (Section 3.5, Footnote 11,
Equation (17)) from Darij Grinberg, Karthik Karnik, and Anya Zhang,
*From Chio Pivotal Condensation to the Matrix-Tree theorem*
(`arXiv:1606.08193v2`, `kazh-gen.tex`, revised 2026-05-07).

## Main declarations

All declarations live in `namespace Papers.arxiv_1606_08193`:

- **Generalized Chio matrix**:
  - `genChioMatrix`, `genChioMatrix_def`, `genChioMatrix_apply`, `map_genChioMatrix`
- **Classical Chio matrix**:
  - `chioMatrix`, `chioMatrix_def`, `chioMatrix_apply`, `chioMatrix_eq_genChioMatrix`,
    `map_chioMatrix`
- **Main determinant theorems and `3 × 3` examples**:
  - `det_genChioMatrix_eq_zero`, `det_genChioMatrix_eq_nPotentAbut_mul_det`
  - `example_genChio_fin3_isNPotent`, `example_genChio_fin3_not_isNPotent`
  - `det_chioMatrix_eq_pow_mul_det`, `det_chioMatrix_eq_condensation`,
    `mul_det_chioMatrix_eq_pow_mul_det_of_condensation`, `example_chio_fin3`
- **Signed Leibniz expansion**:
  - `det_genChioMatrix_leibniz`

## Source correspondence

Anchored to `kazh-gen.tex` (`arXiv:1606.08193v2`, revised 2026-05-07):

- Section 2.1, Theorem 2.1 (lines 168–177, derived via constant `lastIdx` map on lines 409–413):
  `chioMatrix`, `chioMatrix_def`, `chioMatrix_apply`, `chioMatrix_eq_genChioMatrix`,
  `map_chioMatrix`, `det_chioMatrix_eq_pow_mul_det`.
- Section 2.1, Example 2.2 (`n = 3`, lines 179–207):
  `example_chio_fin3`.
- Consistency with `TauCeti`'s `Matrix.mul_det_condensation_eq_pow_mul_det` via `Fin.rev`:
  `det_chioMatrix_eq_condensation`, `mul_det_chioMatrix_eq_pow_mul_det_of_condensation`.
- Section 2.2, Theorem 2.9 (lines 349–371; proof in Section 3.5, lines 1345–1691):
  `genChioMatrix`, `genChioMatrix_def`, `genChioMatrix_apply`, `map_genChioMatrix`,
  `det_genChioMatrix_eq_zero` (part (a)), `det_genChioMatrix_eq_nPotentAbut_mul_det` (part (b)).
- Section 2.2, Example 2.10 (`n = 3`, lines 373–407):
  `example_genChio_fin3_isNPotent`, `example_genChio_fin3_not_isNPotent`.
- Section 3.5, Footnote 11, Equations (16)–(18) (lines 1349–1443):
  `det_genChioMatrix_leibniz`.
-/

@[expose] public section

namespace Papers.arxiv_1606_08193

open Matrix

/-! ### 1. Generalized and Classical Chio Matrices -/

/-- The `(n - 1) × (n - 1)` generalized Chio matrix of an `n × n` matrix `A` (`1 ≤ n`) over a
commutative ring `K` with respect to `f : Fin n → Fin n` (Theorem 2.9), whose `(i, j)`-entry is
`A (castPredIdx i) (castPredIdx j) * A (f (castPredIdx i)) (lastIdx hn) -`
`A (castPredIdx i) (lastIdx hn) * A (f (castPredIdx i)) (castPredIdx j)`. -/
def genChioMatrix {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (f : Fin n → Fin n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) K :=
  Matrix.of fun i j ↦
    A (castPredIdx i) (castPredIdx j) * A (f (castPredIdx i)) (lastIdx hn) -
      A (castPredIdx i) (lastIdx hn) * A (f (castPredIdx i)) (castPredIdx j)

/-- Definitional expansion of `genChioMatrix`. -/
theorem genChioMatrix_def {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (f : Fin n → Fin n) :
    genChioMatrix hn A f = Matrix.of fun i j ↦
      A (castPredIdx i) (castPredIdx j) * A (f (castPredIdx i)) (lastIdx hn) -
        A (castPredIdx i) (lastIdx hn) * A (f (castPredIdx i)) (castPredIdx j) :=
  rfl

/-- Entrywise evaluation of `genChioMatrix`. -/
@[simp, grind =]
theorem genChioMatrix_apply {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (f : Fin n → Fin n) (i j : Fin (n - 1)) :
    genChioMatrix hn A f i j =
      A (castPredIdx i) (castPredIdx j) * A (f (castPredIdx i)) (lastIdx hn) -
        A (castPredIdx i) (lastIdx hn) * A (f (castPredIdx i)) (castPredIdx j) :=
  rfl

/-- Applying a ring homomorphism entrywise preserves `genChioMatrix`. -/
@[simp]
theorem map_genChioMatrix {n : ℕ} (hn : 1 ≤ n) {K S F : Type*} [CommRing K] [CommRing S]
    [FunLike F K S] [RingHomClass F K S] (φ : F)
    (A : Matrix (Fin n) (Fin n) K) (f : Fin n → Fin n) :
    (genChioMatrix hn A f).map φ = genChioMatrix hn (A.map φ) f := by
  ext i j
  simp only [Matrix.map_apply, genChioMatrix_apply, map_sub, map_mul]

/-- The `(n - 1) × (n - 1)` classical Chio condensation matrix of an `n × n` matrix `A`
(`2 ≤ n`) over a commutative ring `K` (Theorem 2.1), pivoted at the bottom-right corner entry
`A (lastIdx _) (lastIdx _)`. -/
def chioMatrix {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n - 1)) (Fin (n - 1)) K :=
  Matrix.of fun i j ↦
    A (castPredIdx i) (castPredIdx j) *
        A (lastIdx (Nat.le_trans (by decide) hn))
          (lastIdx (Nat.le_trans (by decide) hn)) -
      A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
        A (lastIdx (Nat.le_trans (by decide) hn)) (castPredIdx j)

/-- Definitional expansion of `chioMatrix`. -/
theorem chioMatrix_def {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    chioMatrix hn A = Matrix.of fun i j ↦
      A (castPredIdx i) (castPredIdx j) *
          A (lastIdx (Nat.le_trans (by decide) hn))
            (lastIdx (Nat.le_trans (by decide) hn)) -
        A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
          A (lastIdx (Nat.le_trans (by decide) hn)) (castPredIdx j) :=
  rfl

/-- Entrywise evaluation of `chioMatrix`. -/
@[simp, grind =]
theorem chioMatrix_apply {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin (n - 1)) :
    chioMatrix hn A i j =
      A (castPredIdx i) (castPredIdx j) *
          A (lastIdx (Nat.le_trans (by decide) hn))
            (lastIdx (Nat.le_trans (by decide) hn)) -
        A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
          A (lastIdx (Nat.le_trans (by decide) hn)) (castPredIdx j) :=
  rfl

/-- `chioMatrix` is the specialization of `genChioMatrix` to the constant map sending every index
to `lastIdx`. -/
theorem chioMatrix_eq_genChioMatrix {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    chioMatrix hn A =
      genChioMatrix (Nat.le_trans (by decide) hn) A
        (fun _ ↦ lastIdx (Nat.le_trans (by decide) hn)) :=
  rfl

/-- Applying a ring homomorphism entrywise preserves `chioMatrix`. -/
@[simp]
theorem map_chioMatrix {n : ℕ} (hn : 2 ≤ n) {K S F : Type*} [CommRing K] [CommRing S]
    [FunLike F K S] [RingHomClass F K S] (φ : F) (A : Matrix (Fin n) (Fin n) K) :
    (chioMatrix hn A).map φ = chioMatrix hn (A.map φ) := by
  ext i j
  simp only [Matrix.map_apply, chioMatrix_apply, map_sub, map_mul]

/-! ### 2. Invertible-Entries Field Proof and Universal-Identities Lift -/

private theorem det_genChioMatrix_eq_field {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (f : Fin n → Fin n)
    (hA : ∀ i j : Fin n, A i j ≠ 0) :
    (genChioMatrix hn A f).det =
      (∏ i : Fin (n - 1),
          A (castPredIdx i) (lastIdx hn) *
            A (f (castPredIdx i)) (lastIdx hn)) *
        ((matZ hn (K := F) f).det * ((∏ i : Fin n, (A i (lastIdx hn))⁻¹) * A.det)) := by
  let C : Matrix (Fin (n - 1)) (Fin (n - 1)) F := Matrix.of fun i j ↦
    A (castPredIdx i) (castPredIdx j) / A (castPredIdx i) (lastIdx hn) -
      A (f (castPredIdx i)) (castPredIdx j) /
        A (f (castPredIdx i)) (lastIdx hn)
  let D : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    if i = lastIdx hn then A i j / A i (lastIdx hn)
    else A i j / A i (lastIdx hn) - A (f i) j / A (f i) (lastIdx hn)
  let E : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦
    (A i (lastIdx hn))⁻¹ * A i j
  let b : Fin (n - 1) → F := fun i ↦
    A (castPredIdx i) (lastIdx hn) * A (f (castPredIdx i)) (lastIdx hn)
  have hBC : genChioMatrix hn A f = Matrix.of fun i j ↦ b i * C i j := by
    ext i j
    have h1 : A (castPredIdx i) (lastIdx hn) ≠ 0 := hA _ _
    have h2 : A (f (castPredIdx i)) (lastIdx hn) ≠ 0 := hA _ _
    simp only [genChioMatrix_apply, Matrix.of_apply, b, C, mul_sub]
    have ht1 :
        (A (castPredIdx i) (lastIdx hn) *
            A (f (castPredIdx i)) (lastIdx hn)) *
          (A (castPredIdx i) (castPredIdx j) /
            A (castPredIdx i) (lastIdx hn)) =
          A (castPredIdx i) (castPredIdx j) *
            A (f (castPredIdx i)) (lastIdx hn) := by
      rw [mul_comm (A (castPredIdx i) (lastIdx hn)), mul_assoc,
        mul_div_cancel₀ _ h1, mul_comm]
    have ht2 :
        (A (castPredIdx i) (lastIdx hn) *
            A (f (castPredIdx i)) (lastIdx hn)) *
          (A (f (castPredIdx i)) (castPredIdx j) /
            A (f (castPredIdx i)) (lastIdx hn)) =
          A (castPredIdx i) (lastIdx hn) *
            A (f (castPredIdx i)) (castPredIdx j) := by
      rw [mul_assoc, mul_div_cancel₀ _ h2]
    rw [ht1, ht2]
  have hdetB : (genChioMatrix hn A f).det = (∏ i : Fin (n - 1), b i) * C.det := by
    rw [hBC]
    exact det_mul_row_fn C b
  have hD_col : ∀ i : Fin (n - 1), D (castPredIdx i) (lastIdx hn) = 0 := by
    intro i
    simp only [D, Matrix.of_apply, castPredIdx_ne_lastIdx hn i, ↓reduceIte,
      div_self (hA _ _), sub_self]
  have hD_last : D (lastIdx hn) (lastIdx hn) = 1 := by
    simp only [D, Matrix.of_apply, ↓reduceIte, div_self (hA _ _)]
  have hD_sub : (Matrix.of fun i j : Fin (n - 1) ↦
      D (castPredIdx i) (castPredIdx j)) = C := by
    ext i j
    simp only [D, C, Matrix.of_apply, castPredIdx_ne_lastIdx hn i, ↓reduceIte]
  have hdetCD : C.det = D.det := by
    have hred := det_eq_lastIdx_mul_det_castPredIdx hn D hD_col
    rw [hD_last, one_mul, hD_sub] at hred
    exact hred.symm
  have hD_eq : D = matZ hn (K := F) f * E := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum :
        (∑ k : Fin n, matZ hn (K := F) f i k * E k j) =
          E i j - (1 - (kroneckerDelta i (lastIdx hn) : F)) * E (f i) j := by
      calc
        (∑ k : Fin n, matZ hn (K := F) f i k * E k j)
          = ∑ k : Fin n,
              ((kroneckerDelta i k : F) * E k j -
                (1 - (kroneckerDelta i (lastIdx hn) : F)) *
                  ((kroneckerDelta (f i) k : F) * E k j)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [matZ_apply]
            ring
        _ = (∑ k : Fin n, (kroneckerDelta i k : F) * E k j) -
              (1 - (kroneckerDelta i (lastIdx hn) : F)) *
                (∑ k : Fin n, (kroneckerDelta (f i) k : F) * E k j) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = E i j - (1 - (kroneckerDelta i (lastIdx hn) : F)) * E (f i) j := by
            rw [sum_kroneckerDelta_mul, sum_kroneckerDelta_mul]
    rw [hsum]
    by_cases hi : i = lastIdx hn
    · simp only [D, E, Matrix.of_apply, hi, ↓reduceIte, kroneckerDelta_self, sub_self,
        zero_mul, sub_zero, div_eq_inv_mul]
    · simp only [D, E, Matrix.of_apply, hi, ↓reduceIte, kroneckerDelta_of_ne hi, sub_zero,
        one_mul, div_eq_inv_mul]
  have hE : E.det = (∏ i : Fin n, (A i (lastIdx hn))⁻¹) * A.det :=
    det_mul_row_fn A (fun i ↦ (A i (lastIdx hn))⁻¹)
  rw [hdetB, hdetCD, hD_eq, Matrix.det_mul, hE]

private theorem det_genChioMatrix_eq_zero_field {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) {f : Fin n → Fin n}
    (hfn : f (lastIdx hn) = lastIdx hn) (hf : ¬ IsNPotent hn f)
    (hA : ∀ i j : Fin n, A i j ≠ 0) :
    (genChioMatrix hn A f).det = 0 := by
  rw [det_genChioMatrix_eq_field hn A f hA, det_matZ_eq_zero hn hfn hf, zero_mul, mul_zero]

private theorem det_genChioMatrix_eq_nPotentAbut_mul_det_field {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f)
    (hA : ∀ i j : Fin n, A i j ≠ 0) :
    (genChioMatrix (Nat.le_trans (by decide) hn) A f).det = nPotentAbut hn hf A * A.det := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  rw [det_genChioMatrix_eq_field hn1 A f hA, det_matZ_eq_one hn1 hf, one_mul,
    ← mul_assoc, prod_univ_castPredIdx hn1 (fun i ↦ (A i (lastIdx hn1))⁻¹)]
  have hsplit :
      (∏ i : Fin (n - 1),
          A (castPredIdx i) (lastIdx hn1) *
            A (f (castPredIdx i)) (lastIdx hn1)) =
        (∏ i : Fin (n - 1), A (castPredIdx i) (lastIdx hn1)) *
          (∏ i : Fin (n - 1), A (f (castPredIdx i)) (lastIdx hn1)) :=
    Finset.prod_mul_distrib
  have hcancel :
      (∏ i : Fin (n - 1), A (castPredIdx i) (lastIdx hn1)) *
          (∏ i : Fin (n - 1), (A (castPredIdx i) (lastIdx hn1))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hA _ _)
  have hcoeff :
      ((∏ i : Fin (n - 1),
            A (castPredIdx i) (lastIdx hn1) *
              A (f (castPredIdx i)) (lastIdx hn1)) *
          ∏ i : Fin (n - 1), (A (castPredIdx i) (lastIdx hn1))⁻¹) *
        (A (lastIdx hn1) (lastIdx hn1))⁻¹ =
        nPotentAbut hn hf A := by
    calc
      ((∏ i : Fin (n - 1),
            A (castPredIdx i) (lastIdx hn1) *
              A (f (castPredIdx i)) (lastIdx hn1)) *
          ∏ i : Fin (n - 1), (A (castPredIdx i) (lastIdx hn1))⁻¹) *
        (A (lastIdx hn1) (lastIdx hn1))⁻¹
        = ((∏ i : Fin (n - 1), A (castPredIdx i) (lastIdx hn1)) *
              (∏ i : Fin (n - 1), (A (castPredIdx i) (lastIdx hn1))⁻¹)) *
            ((∏ i : Fin (n - 1), A (f (castPredIdx i)) (lastIdx hn1)) *
              (A (lastIdx hn1) (lastIdx hn1))⁻¹) := by
          rw [hsplit]
          ring
      _ = (∏ i : Fin (n - 1), A (f (castPredIdx i)) (lastIdx hn1)) *
            (A (lastIdx hn1) (lastIdx hn1))⁻¹ := by
          rw [hcancel, one_mul]
      _ = (A (lastIdx hn1) (lastIdx hn1) * nPotentAbut hn hf A) *
            (A (lastIdx hn1) (lastIdx hn1))⁻¹ := by
          rw [← mul_nPotentAbut_eq_prod hn hf A]
      _ = nPotentAbut hn hf A := by
          rw [mul_right_comm, mul_inv_cancel₀ (hA _ _), one_mul]
  rw [← mul_assoc, hcoeff]

private theorem mvPolynomialX_map_algebraMap_ne_zero (n : ℕ) (i j : Fin n) :
    (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).map
        (algebraMap (MvPolynomial (Fin n × Fin n) ℤ)
          (FractionRing (MvPolynomial (Fin n × Fin n) ℤ))) i j ≠ 0 := by
  intro h
  rw [Matrix.map_apply, Matrix.mvPolynomialX_apply] at h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n × Fin n) ℤ)
    (FractionRing (MvPolynomial (Fin n × Fin n) ℤ))
  have hzero : (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℤ) = 0 :=
    hinj (h.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero (i, j) hzero

/-- Theorem 2.9(a) (Generalized Chio condensation, vanishing case): if `1 ≤ n` and
`f : Fin n → Fin n` fixes `lastIdx hn` but is not `n`-potent, then `(genChioMatrix hn A f).det = 0`
for any `n × n` matrix `A` over a commutative ring `K`. -/
theorem det_genChioMatrix_eq_zero {n : ℕ} (hn : 1 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) {f : Fin n → Fin n}
    (hfn : f (lastIdx hn) = lastIdx hn) (hf : ¬ IsNPotent hn f) :
    (genChioMatrix hn A f).det = 0 := by
  let P := MvPolynomial (Fin n × Fin n) ℤ
  let F := FractionRing P
  let ι : P →+* F := algebraMap P F
  let AX : Matrix (Fin n) (Fin n) P := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  have hF : (genChioMatrix hn (AX.map ι) f).det = 0 :=
    det_genChioMatrix_eq_zero_field hn (AX.map ι) hfn hf
      (mvPolynomialX_map_algebraMap_ne_zero n)
  have hP : (genChioMatrix hn AX f).det = 0 := by
    apply IsFractionRing.injective P F
    change ι (genChioMatrix hn AX f).det = ι 0
    rw [ι.map_det, RingHom.mapMatrix_apply, map_genChioMatrix, hF, map_zero]
  let φ : P →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun p : Fin n × Fin n ↦ A p.1 p.2)
  have hAX : AX.map φ = A := Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom K) A
  calc
    (genChioMatrix hn A f).det = (genChioMatrix hn (AX.map φ) f).det := by rw [hAX]
    _ = ((genChioMatrix hn AX f).map φ).det := by rw [← map_genChioMatrix]
    _ = φ (genChioMatrix hn AX f).det := by rw [φ.map_det, RingHom.mapMatrix_apply]
    _ = 0 := by rw [hP, map_zero]

/-- Theorem 2.9(b) (Generalized Chio condensation, `n`-potent case): if `2 ≤ n` and
`f : Fin n → Fin n` is `n`-potent, then
`(genChioMatrix _ A f).det = nPotentAbut hn hf A * A.det` for any `n × n` matrix `A` over a
commutative ring `K`. -/
theorem det_genChioMatrix_eq_nPotentAbut_mul_det {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) :
    (genChioMatrix (Nat.le_trans (by decide) hn) A f).det = nPotentAbut hn hf A * A.det := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  let P := MvPolynomial (Fin n × Fin n) ℤ
  let F := FractionRing P
  let ι : P →+* F := algebraMap P F
  let AX : Matrix (Fin n) (Fin n) P := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  have hF : (genChioMatrix hn1 (AX.map ι) f).det = nPotentAbut hn hf (AX.map ι) * (AX.map ι).det :=
    det_genChioMatrix_eq_nPotentAbut_mul_det_field hn (AX.map ι) hf
      (mvPolynomialX_map_algebraMap_ne_zero n)
  have hP : (genChioMatrix hn1 AX f).det = nPotentAbut hn hf AX * AX.det := by
    apply IsFractionRing.injective P F
    change ι (genChioMatrix hn1 AX f).det = ι (nPotentAbut hn hf AX * AX.det)
    rw [ι.map_det, RingHom.mapMatrix_apply, map_genChioMatrix, hF, map_mul, map_nPotentAbut,
      ι.map_det, RingHom.mapMatrix_apply]
  let φ : P →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun p : Fin n × Fin n ↦ A p.1 p.2)
  have hAX : AX.map φ = A := Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom K) A
  calc
    (genChioMatrix hn1 A f).det = (genChioMatrix hn1 (AX.map φ) f).det := by rw [hAX]
    _ = ((genChioMatrix hn1 AX f).map φ).det := by rw [← map_genChioMatrix]
    _ = φ (genChioMatrix hn1 AX f).det := by rw [φ.map_det, RingHom.mapMatrix_apply]
    _ = φ (nPotentAbut hn hf AX * AX.det) := by rw [hP]
    _ = nPotentAbut hn hf (AX.map φ) * (AX.map φ).det := by
        rw [map_mul, map_nPotentAbut, φ.map_det, RingHom.mapMatrix_apply]
    _ = nPotentAbut hn hf A * A.det := by rw [hAX]

/-! ### 3. `n = 3` Examples of Generalized Chio Condensation -/

/-- Example 2.10(1): explicit `3 × 3` example of generalized Chio condensation for the `3`-potent
map `![2, 0, 2]`: gives the concrete `2 × 2` matrix, shows `nPotentAbut` equals `A 0 2`, and
concludes `(genChioMatrix _ A ![2, 0, 2]).det = A 0 2 * A.det`. -/
theorem example_genChio_fin3_isNPotent {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) :
    genChioMatrix (by decide : 1 ≤ 3) A ![2, 0, 2] =
        Matrix.of
          ![![A 0 0 * A 2 2 - A 0 2 * A 2 0, A 0 1 * A 2 2 - A 0 2 * A 2 1],
            ![A 1 0 * A 0 2 - A 1 2 * A 0 0, A 1 1 * A 0 2 - A 1 2 * A 0 1]] ∧
      nPotentAbut (by decide : 2 ≤ 3) example_isNPotent_fin3 A = A 0 2 ∧
      (genChioMatrix (by decide : 1 ≤ 3) A ![2, 0, 2]).det = A 0 2 * A.det := by
  have hlast : lastIdx (by decide : 1 ≤ 3) = 2 := Fin.ext (by simp)
  have h0 : (castPredIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (by simp)
  have h1 : (castPredIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (by simp)
  have hmat :
      genChioMatrix (by decide : 1 ≤ 3) A ![2, 0, 2] =
        Matrix.of
          ![![A 0 0 * A 2 2 - A 0 2 * A 2 0, A 0 1 * A 2 2 - A 0 2 * A 2 1],
            ![A 1 0 * A 0 2 - A 1 2 * A 0 0, A 1 1 * A 0 2 - A 1 2 * A 0 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [genChioMatrix_apply, hlast, h0, h1]
  have hg : (![2, 0, 2] : Fin 3 → Fin 3) (castPredIdx (0 : Fin 2)) =
      lastIdx (by decide : 1 ≤ 3) := by
    rw [h0, hlast]
    rfl
  have habut : nPotentAbut (by decide : 2 ≤ 3) example_isNPotent_fin3 A = A 0 2 := by
    rw [nPotentAbut_eq_prod_erase (by decide : 2 ≤ 3) example_isNPotent_fin3 A hg]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.prod_singleton, h1, hlast]
    rfl
  have hdet : (genChioMatrix (by decide : 1 ≤ 3) A ![2, 0, 2]).det = A 0 2 * A.det := by
    rw [det_genChioMatrix_eq_nPotentAbut_mul_det (by decide : 2 ≤ 3) A
      example_isNPotent_fin3, habut]
  exact ⟨hmat, habut, hdet⟩

/-- Example 2.10(2): explicit `3 × 3` example of generalized Chio condensation for the
non-`3`-potent map `![0, 0, 2]`: shows non-`3`-potency, gives the concrete `2 × 2` matrix, and
concludes its determinant is `0`. -/
theorem example_genChio_fin3_not_isNPotent {K : Type*} [CommRing K]
    (A : Matrix (Fin 3) (Fin 3) K) :
    ¬ IsNPotent (by decide : 1 ≤ 3) (![0, 0, 2] : Fin 3 → Fin 3) ∧
      genChioMatrix (by decide : 1 ≤ 3) A ![0, 0, 2] =
        Matrix.of
          ![![A 0 0 * A 0 2 - A 0 2 * A 0 0, A 0 1 * A 0 2 - A 0 2 * A 0 1],
            ![A 1 0 * A 0 2 - A 1 2 * A 0 0, A 1 1 * A 0 2 - A 1 2 * A 0 1]] ∧
      (genChioMatrix (by decide : 1 ≤ 3) A ![0, 0, 2]).det = 0 := by
  have hlast : lastIdx (by decide : 1 ≤ 3) = 2 := Fin.ext (by simp)
  have h0 : (castPredIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (by simp)
  have h1 : (castPredIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (by simp)
  have hnot : ¬ IsNPotent (by decide : 1 ≤ 3) (![0, 0, 2] : Fin 3 → Fin 3) := by
    rw [isNPotent_iff_forall_iterate_sub_one]
    decide
  have hmat :
      genChioMatrix (by decide : 1 ≤ 3) A ![0, 0, 2] =
        Matrix.of
          ![![A 0 0 * A 0 2 - A 0 2 * A 0 0, A 0 1 * A 0 2 - A 0 2 * A 0 1],
            ![A 1 0 * A 0 2 - A 1 2 * A 0 0, A 1 1 * A 0 2 - A 1 2 * A 0 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [genChioMatrix_apply, hlast, h0, h1]
  have hfn : (![0, 0, 2] : Fin 3 → Fin 3) (lastIdx (by decide : 1 ≤ 3)) =
      lastIdx (by decide : 1 ≤ 3) := by
    rw [hlast]
    rfl
  have hdet : (genChioMatrix (by decide : 1 ≤ 3) A ![0, 0, 2]).det = 0 :=
    det_genChioMatrix_eq_zero (by decide : 1 ≤ 3) A hfn hnot
  exact ⟨hnot, hmat, hdet⟩

/-! ### 4. Classical Chio Pivotal Condensation and `TauCeti` Consistency -/

/-- Theorem 2.1 (Classical Chio pivotal condensation): for `2 ≤ n` and any `n × n` matrix `A` over
a commutative ring `K`,
`(chioMatrix hn A).det = A (lastIdx _) (lastIdx _) ^ (n - 2) * A.det`. -/
theorem det_chioMatrix_eq_pow_mul_det {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    (chioMatrix hn A).det =
      A (lastIdx (Nat.le_trans (by decide) hn))
          (lastIdx (Nat.le_trans (by decide) hn)) ^ (n - 2) * A.det := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  let f : Fin n → Fin n := fun _ ↦ lastIdx hn1
  have hf : IsNPotent hn1 f :=
    (isNPotent_iff hn1 f).mpr ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩
  rw [chioMatrix_eq_genChioMatrix hn A, det_genChioMatrix_eq_nPotentAbut_mul_det hn A hf,
    nPotentAbut_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ f i = lastIdx hn1) = Finset.univ := by
    ext i
    simp [f]
  have hempty :
      (Finset.univ.filter fun i : Fin (n - 1) ↦ f (castPredIdx i) ≠ lastIdx hn1) = ∅ := by
    ext i
    simp [f]
  rw [hfilt, Finset.card_univ, Fintype.card_fin, hempty, Finset.prod_empty, mul_one]

/-- Consistency with `TauCeti` condensation via index reversal `Fin.rev`: the determinant of
`chioMatrix` on `Fin (m + 2)` equals the determinant of the top-left `TauCeti` condensation matrix
of `A.submatrix Fin.rev Fin.rev`. -/
theorem det_chioMatrix_eq_condensation {m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) :
    (chioMatrix (Nat.le_add_left 2 m) A).det =
      (Matrix.of fun i j : Fin (m + 1) ↦
        A.submatrix Fin.rev Fin.rev 0 0 *
            A.submatrix Fin.rev Fin.rev i.succ j.succ -
          A.submatrix Fin.rev Fin.rev i.succ 0 *
            A.submatrix Fin.rev Fin.rev 0 j.succ).det := by
  let e : Equiv.Perm (Fin (m + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev0 :
      Fin.rev (0 : Fin (m + 2)) = lastIdx (Nat.le_trans (by decide) (Nat.le_add_left 2 m)) :=
    Fin.ext (by simp [val_lastIdx])
  have hrev_succ : ∀ i : Fin (m + 1),
      Fin.rev (i.succ : Fin (m + 2)) = castPredIdx (e i) := fun i ↦
    Fin.ext (by simp [e, val_castPredIdx])
  have hmat :
      (chioMatrix (Nat.le_add_left 2 m) A).submatrix e e =
        Matrix.of fun i j : Fin (m + 1) ↦
          A.submatrix Fin.rev Fin.rev 0 0 *
              A.submatrix Fin.rev Fin.rev i.succ j.succ -
            A.submatrix Fin.rev Fin.rev i.succ 0 *
              A.submatrix Fin.rev Fin.rev 0 j.succ := by
    ext i j
    simp only [Matrix.submatrix_apply, chioMatrix_apply, Matrix.of_apply, ← hrev0, ← hrev_succ]
    rw [mul_comm (A (Fin.rev 0) (Fin.rev 0))]
  rw [← hmat, Matrix.det_submatrix_equiv_self e]

/-- Multiplying `det_chioMatrix_eq_condensation` by the bottom-right pivot recovers the
index-reversed `TauCeti` identity `Matrix.mul_det_condensation_eq_pow_mul_det`. -/
theorem mul_det_chioMatrix_eq_pow_mul_det_of_condensation {m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) :
    A (lastIdx (Nat.le_trans (by decide) (Nat.le_add_left 2 m)))
        (lastIdx (Nat.le_trans (by decide) (Nat.le_add_left 2 m))) *
        (chioMatrix (Nat.le_add_left 2 m) A).det =
      A (lastIdx (Nat.le_trans (by decide) (Nat.le_add_left 2 m)))
          (lastIdx (Nat.le_trans (by decide) (Nat.le_add_left 2 m))) ^ (m + 1) *
        A.det := by
  let e : Equiv.Perm (Fin (m + 2)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev0 :
      Fin.rev (0 : Fin (m + 2)) = lastIdx (Nat.le_trans (by decide) (Nat.le_add_left 2 m)) :=
    Fin.ext (by simp [val_lastIdx])
  have hcond := Matrix.mul_det_condensation_eq_pow_mul_det (A.submatrix Fin.rev Fin.rev)
  rw [← det_chioMatrix_eq_condensation A] at hcond
  have hdetA : (A.submatrix Fin.rev Fin.rev).det = A.det :=
    Matrix.det_submatrix_equiv_self e A
  simpa only [Matrix.submatrix_apply, hrev0, hdetA] using hcond

/-- Example 2.2: explicit `3 × 3` example of classical Chio pivotal condensation. -/
theorem example_chio_fin3 {K : Type*} [CommRing K] (a a' a'' b b' b'' c c' c'' : K) :
    (Matrix.of
        ![![a * c'' - a'' * c, a' * c'' - a'' * c'],
          ![b * c'' - b'' * c, b' * c'' - b'' * c']]).det =
      c'' ^ (3 - 2) *
        (Matrix.of ![![a, a', a''], ![b, b', b''], ![c, c', c'']]).det := by
  let A : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of ![![a, a', a''], ![b, b', b''], ![c, c', c'']]
  have hlast : lastIdx (by decide : 1 ≤ 3) = 2 := Fin.ext (by simp)
  have h0 : (castPredIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (by simp)
  have h1 : (castPredIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (by simp)
  have hchio :
      chioMatrix (by decide : 2 ≤ 3) A =
        Matrix.of
          ![![a * c'' - a'' * c, a' * c'' - a'' * c'],
            ![b * c'' - b'' * c, b' * c'' - b'' * c']] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chioMatrix_apply, A, hlast, h0, h1]
  have hdet := det_chioMatrix_eq_pow_mul_det (by decide : 2 ≤ 3) A
  rw [hchio, hlast] at hdet
  exact hdet

/-! ### 5. Signed Leibniz Expansion (Section 3.5, Footnote 11, Equation (17)) -/

/-- Section 3.5, Footnote 11, Equation (17): signed Leibniz permutation-sum expansion of
Theorem 2.9(b) for `2 ≤ n` and an `n`-potent map `f` over any commutative ring `K`. -/
theorem det_genChioMatrix_leibniz {n : ℕ} (hn : 2 ≤ n) {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) {f : Fin n → Fin n}
    (hf : IsNPotent (Nat.le_trans (by decide) hn) f) :
    (∑ σ : Equiv.Perm (Fin (n - 1)),
        ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ i : Fin (n - 1),
            (A (castPredIdx i) (castPredIdx (σ i)) *
                A (f (castPredIdx i)) (lastIdx (Nat.le_trans (by decide) hn)) -
              A (castPredIdx i) (lastIdx (Nat.le_trans (by decide) hn)) *
                A (f (castPredIdx i)) (castPredIdx (σ i)))) =
      nPotentAbut hn hf A *
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, A i (σ i) := by
  let hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have hlhs :
      (∑ σ : Equiv.Perm (Fin (n - 1)),
          ((Equiv.Perm.sign σ : ℤ) : K) *
            ∏ i : Fin (n - 1),
              (A (castPredIdx i) (castPredIdx (σ i)) *
                  A (f (castPredIdx i)) (lastIdx hn1) -
                A (castPredIdx i) (lastIdx hn1) *
                  A (f (castPredIdx i)) (castPredIdx (σ i)))) =
        (genChioMatrix hn1 A f).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, genChioMatrix_apply]
  have hrhs :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin n, A i (σ i)) =
        A.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
  rw [hlhs, hrhs]
  exact det_genChioMatrix_eq_nPotentAbut_mul_det hn A hf

end Papers.arxiv_1606_08193
