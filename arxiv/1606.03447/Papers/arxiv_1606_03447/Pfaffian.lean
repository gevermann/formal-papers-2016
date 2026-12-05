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

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
public import Papers.arxiv_1606_03447.Defs

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley

/-!
# Pfaffian Recurrences, Bordered Expansions, and Lucas-Sequence Closed Forms

Section 2 Pfaffian theory, bordered submatrix expansions, decoupled recurrence, Cayley determinant
identities, and exact Lucas-sequence closed forms for Fatih Yilmaz, Tomohiro Sogabe, and Emrullah
Kirklar, *On Pfaffian and determinant of one type of skew centrosymmetric matrices*
(`arXiv:1606.03447v1`, `main.tex`).

## Main declarations

- **Concrete low-order matrices and Pfaffian base cases**:
  - `skewCentroF_one_eq`, `skewCentroG_one_eq`, `skewCentroF_five_eq`: explicit $2 \times 2$ and
    $10 \times 10$ matrix forms of $\mathcal{F}_2$, $\mathcal{G}_2$, and $\mathcal{F}_{10}$.
  - `pfaffian_skewCentroF_zero`, `pfaffian_skewCentroG_zero`, `pfaffian_skewCentroF_one`,
    `pfaffian_skewCentroG_one`: Pfaffians in degrees $k = 0$ and $k = 1$.
- **Bordered structure, auxiliary submatrix $\mathcal{M}_{2t}$, and Laplace-type expansions**:
  - `submatrixM`, `submatrixM_def`, `submatrixM_apply`, `transpose_submatrixM`,
    `submatrixM_apply_self`, `map_submatrixM`: the $2t \times 2t$ leading principal submatrix
    $\mathcal{M}_{2t}(a, b)$ of $\mathcal{F}_{2t+2}$.
  - `skewCentroF_succ_inner_eq_skewCentroG`, `submatrixM_succ_inner_eq_skewCentroF`: inner block
    identifications for $\mathcal{F}_{2t+2}$ and $\mathcal{M}_{2t+2}$.
  - `pfaffian_neg_reversal_mul_mul`: invariance of the Pfaffian of an alternating $2m \times 2m$
    matrix under skew-centrosymmetric reversal $-(J B J)$.
  - `pfaffian_submatrixM_succ`, `pfaffian_skewCentroF_add_two`: Pfaffian expansion identities
    $\mathrm{Pf}(\mathcal{M}_{2t+2}) = a\,\mathrm{Pf}(\mathcal{F}_{2t})$ and
    $\mathrm{Pf}(\mathcal{F}_{2t+4}) = b\,\mathrm{Pf}(\mathcal{G}_{2t+2}) +
    a\,\mathrm{Pf}(\mathcal{M}_{2t+2})$.
- **Coupled recurrence evaluation, Cayley determinant formulas, and decoupled recurrence**:
  - `pfaffian_skewCentroF`, `pfaffian_skewCentroG`, `pfaffian_skewCentroF_coupled_rec`,
    `pfaffian_skewCentroG_coupled_rec`: $\mathrm{Pf}(\mathcal{F}_{2k}) = f_k$,
    $\mathrm{Pf}(\mathcal{G}_{2k}) = g_k$, and direct coupled Pfaffian recurrences over any
    commutative ring.
  - `det_skewCentroF_eq_recF_sq`, `det_skewCentroG_eq_recG_sq`: Cayley consequences
    $\det(\mathcal{F}_{2k}) = f_k^2$ and $\det(\mathcal{G}_{2k}) = g_k^2$.
  - `recF_eq_signed_rec`, `pfaffian_skewCentroF_rec`: decoupled recurrence
    $f_k = (-1)^{k-1} b f_{k-1} + a^2 f_{k-2}$ for $k \ge 1$ and the corresponding Pfaffian
    three-term recurrence for $k \ge 2$.
- **Exact Lucas-sequence bridge**:
  - `recF_eq_signed_lucasU`, `recG_eq_signed_lucasU`, `pfaffian_skewCentroF_eq_signed_lucasU`,
    `pfaffian_skewCentroG_eq_signed_lucasU`, `det_skewCentroF_eq_lucasU_sq`,
    `det_skewCentroG_eq_lucasU_sq`: closed-form identification with `LinearRecurrence.lucasU` and
    mod-$4$ sign pattern `neg_one_pow_div_two_eq_ite`.

## Source correspondence

- Section 2, $10 \times 10$ example and $k = 1$ base cases (`main.tex`, lines 141–160, 182–210):
  `skewCentroF_five_eq`, `skewCentroF_one_eq`, `skewCentroG_one_eq`, `pfaffian_skewCentroF_zero`,
  `pfaffian_skewCentroG_zero`, `pfaffian_skewCentroF_one`, `pfaffian_skewCentroG_one`.
- Section 2, bordered expansion equations (1)–(4) (`main.tex`, lines 213–258):
  `submatrixM`, `submatrixM_two_one_eq_neg`, `skewCentroF_succ_inner_eq_skewCentroG`,
  `submatrixM_succ_inner_eq_skewCentroF`, `pfaffian_submatrixM_succ`,
  `pfaffian_skewCentroF_add_two`.
- Section 2, Theorem 4 and Cayley identity (`main.tex`, lines 84–89, 172–179):
  `pfaffian_skewCentroF`, `pfaffian_skewCentroG`, `det_skewCentroF_eq_recF_sq`,
  `det_skewCentroG_eq_recG_sq`.
- Section 2, Corollary 5 (`main.tex`, lines 261–263): `recF_eq_signed_rec`,
  `pfaffian_skewCentroF_rec`, `erratum_cor1_f_one_ne_one`, `erratum_cor1_no_seq_with_f_one_eq_one`.
- Sections 2 and 4, general second-order Lucas representation (`main.tex`, lines 60–62, 469–506):
  `recF_eq_signed_lucasU`, `pfaffian_skewCentroF_eq_signed_lucasU`,
  `det_skewCentroF_eq_lucasU_sq`, `neg_one_pow_div_two_eq_ite`.

## Formalization notes

1. **Display typo in $\mathcal{M}_{2t}$ (`main.tex`, line 242, eq. (3))**: row $3$, column $2$
   ($1$-indexed; `(2, 1)` in $0$-indexed coordinates) of $\mathcal{M}_{2t}$ is printed as $a$
   rather than $-a$. Because $\mathcal{M}_{2t}$ is a principal submatrix of the skew-symmetric
   matrix $\mathcal{F}_{2t+2}$ and entry `(1, 2)` is $a$, entry `(2, 1)` equals $-a$ for all
   $t \ge 2$ (`submatrixM_two_one_eq_neg`). This does not affect equation (4), whose first-row
   Pfaffian expansion deletes both rows and columns $1$ and $2$ ($1$-indexed).
2. **Initial-value typo in Corollary 5 (`main.tex`, line 262)**: Corollary 5 states
   $f_n = (-1)^{n-1} b f_{n-1} + a^2 f_{n-2}$ with $f_{-1} = 0$ and $f_1 = 1$, whereas Definition 3
   and Theorem 4 specify $f_{-1} = 0$, $f_0 = 1$, and $f_1 = b$. With $f_{-1} = 0$ and $f_0 = 1$,
   the decoupled recurrence holds for all $k \ge 1$ (`recF_eq_signed_rec`). In contrast, at
   $(a, b) = (1, 2)$ over $\mathbb{Z}$, $f_1 = \mathrm{Pf}(\mathcal{F}_2) = 2 \neq 1$
   (`erratum_cor1_f_one_ne_one`), and no integer sequence $h : \mathbb{Z} \to \mathbb{Z}$ can
   simultaneously satisfy $h(-1) = 0$, $h(1) = 1$, and the recurrence at $k = 1$ since
   $1 = 2 h(0)$ has no solution in $\mathbb{Z}$ (`erratum_cor1_no_seq_with_f_one_eq_one`).
-/

public section

namespace Papers.arxiv_1606_03447

open scoped Matrix

/-! ### Concrete Low-Order Matrices and Pfaffian Base Cases -/

/-- Explicit $2 \times 2$ form of $\mathcal{F}_2(a, b) = \begin{pmatrix} 0 & b \\ -b & 0
\end{pmatrix}$. -/
theorem skewCentroF_one_eq {R : Type*} [Ring R] (a b : R) :
    skewCentroF 1 a b = Matrix.of ![![0, b], ![-b, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewCentroF_apply_val]

/-- Explicit $2 \times 2$ form of $\mathcal{G}_2(a, b) = \begin{pmatrix} 0 & -b \\ b & 0
\end{pmatrix}$. -/
theorem skewCentroG_one_eq {R : Type*} [Ring R] (a b : R) :
    skewCentroG 1 a b = Matrix.of ![![0, -b], ![b, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewCentroG_apply_val]

/-- Explicit $10 \times 10$ matrix form of $\mathcal{F}_{10}(a, b)$ (`skewCentroF 5 a b`), with two
$5 \times 5$ skew-symmetric tridiagonal blocks $A_5(a)$ on the block diagonal and alternating
anti-diagonal blocks $B_5(b)$ and $-B_5(b)$ off the block diagonal. -/
theorem skewCentroF_five_eq {R : Type*} [Ring R] (a b : R) :
    skewCentroF 5 a b =
      Matrix.of
        ![![0,  a,  0,  0,  0,  0,  0,  0,  0,  b],
          ![-a, 0,  a,  0,  0,  0,  0,  0, -b,  0],
          ![0, -a,  0,  a,  0,  0,  0,  b,  0,  0],
          ![0,  0, -a,  0,  a,  0, -b,  0,  0,  0],
          ![0,  0,  0, -a,  0,  b,  0,  0,  0,  0],
          ![0,  0,  0,  0, -b,  0,  a,  0,  0,  0],
          ![0,  0,  0,  b,  0, -a,  0,  a,  0,  0],
          ![0,  0, -b,  0,  0,  0, -a,  0,  a,  0],
          ![0,  b,  0,  0,  0,  0,  0, -a,  0,  a],
          ![-b, 0,  0,  0,  0,  0,  0,  0, -a,  0]] := by
  ext i j
  rw [skewCentroF_apply_val]
  fin_cases i <;> fin_cases j <;> simp [pow_succ]

/-- The Pfaffian of the $0 \times 0$ matrix $\mathcal{F}_0(a, b)$ is $1$. -/
@[grind =]
theorem pfaffian_skewCentroF_zero {R : Type*} [CommRing R] (a b : R) :
    (skewCentroF 0 a b).pfaffian = 1 :=
  Matrix.pfaffian_zero_dim _

/-- The Pfaffian of the $0 \times 0$ companion matrix $\mathcal{G}_0(a, b)$ is $1$. -/
@[grind =]
theorem pfaffian_skewCentroG_zero {R : Type*} [CommRing R] (a b : R) :
    (skewCentroG 0 a b).pfaffian = 1 :=
  Matrix.pfaffian_zero_dim _

/-- In degree $k = 1$, the Pfaffian of the $2 \times 2$ matrix $\mathcal{F}_2(a, b)$ equals $b$. -/
theorem pfaffian_skewCentroF_one {R : Type*} [CommRing R] (a b : R) :
    (skewCentroF 1 a b).pfaffian = b := by
  rw [Matrix.pfaffian_fin_two, skewCentroF_apply_val]
  simp

/-- In degree $k = 1$, the Pfaffian of the $2 \times 2$ companion matrix $\mathcal{G}_2(a, b)$
equals $-b$. -/
theorem pfaffian_skewCentroG_one {R : Type*} [CommRing R] (a b : R) :
    (skewCentroG 1 a b).pfaffian = -b := by
  rw [skewCentroG_eq_skewCentroF_neg, pfaffian_skewCentroF_one]

/-! ### Bordered Structure, Auxiliary Submatrix $\mathcal{M}_{2t}$, and Pfaffian Expansions -/

/-- The $2t \times 2t$ leading principal submatrix $\mathcal{M}_{2t}(a, b)$ obtained by deleting
the last two rows and columns of $\mathcal{F}_{2t+2}(a, b)$. -/
def submatrixM {R : Type*} [Ring R] (t : ℕ) (a b : R) :
    Matrix (Fin (2 * t)) (Fin (2 * t)) R :=
  (skewCentroF (t + 1) a b).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))

lemma submatrixM_def {R : Type*} [Ring R] (t : ℕ) (a b : R) :
    submatrixM t a b =
      (skewCentroF (t + 1) a b).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
  rfl

@[simp, grind =]
lemma submatrixM_apply {R : Type*} [Ring R] {t : ℕ} (a b : R) (i j : Fin (2 * t)) :
    submatrixM t a b i j =
      skewCentroF (t + 1) a b (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) := by
  rfl

@[simp]
lemma transpose_submatrixM {R : Type*} [Ring R] {t : ℕ} (a b : R) :
    (submatrixM t a b)ᵀ = -submatrixM t a b := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, submatrixM_apply]
  exact congr_fun (congr_fun (transpose_skewCentroF a b) _) _

@[grind =]
lemma submatrixM_apply_self {R : Type*} [Ring R] {t : ℕ} (a b : R) (i : Fin (2 * t)) :
    submatrixM t a b i i = 0 := by
  simp

@[simp]
lemma map_submatrixM {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (t : ℕ) (a b : R) :
    (submatrixM t a b).map f = submatrixM t (f a) (f b) := by
  ext i j
  rw [Matrix.map_apply, submatrixM_apply, submatrixM_apply, ← map_skewCentroF, Matrix.map_apply]

/-- For every $m \in \mathbb{N}$ ($t = m + 2 \ge 2$), the $0$-indexed entry `(2, 1)` ($1$-indexed
entry `(3, 2)`) of $\mathcal{M}_{2(m+2)}(a, b)$ equals $-a$. -/
theorem submatrixM_two_one_eq_neg {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    submatrixM (m + 2) a b ⟨2, by omega⟩ ⟨1, by omega⟩ = -a := by
  rw [submatrixM_apply, skewCentroF_apply_val]
  have h2 : ((Fin.castLE (by omega) (⟨2, by omega⟩ : Fin (2 * (m + 2))) :
    Fin (2 * (m + 3))) : ℕ) = 2 := rfl
  have h1 : ((Fin.castLE (by omega) (⟨1, by omega⟩ : Fin (2 * (m + 2))) :
    Fin (2 * (m + 3))) : ℕ) = 1 := rfl
  split_ifs <;> try omega
  rfl

/-- Deleting the first row/column `0` and last row/column `2 * t + 1` of $\mathcal{F}_{2t+2}(a, b)$
yields the companion $2t \times 2t$ matrix $\mathcal{G}_{2t}(a, b)$. -/
theorem skewCentroF_succ_inner_eq_skewCentroG {R : Type*} [Ring R] (t : ℕ) (a b : R) :
    (skewCentroF (t + 1) a b).submatrix
      (fun i : Fin (2 * t) ↦ ⟨(i : ℕ) + 1, by omega⟩)
      (fun i : Fin (2 * t) ↦ ⟨(i : ℕ) + 1, by omega⟩) = skewCentroG t a b := by
  ext i j
  simp only [Matrix.submatrix_apply, skewCentroF_apply_val, skewCentroG_apply_val]
  have hanti : ((i : ℕ) + 1 + ((j : ℕ) + 1) + 1 = 2 * (t + 1)) ↔
      ((i : ℕ) + (j : ℕ) + 1 = 2 * t) := by omega
  have hblk : (((i : ℕ) + 1 < t + 1) ↔ ((j : ℕ) + 1 < t + 1)) ↔
      (((i : ℕ) < t) ↔ ((j : ℕ) < t)) := by omega
  have hsup : ((j : ℕ) + 1 = (i : ℕ) + 1 + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by omega
  have hsub : ((i : ℕ) + 1 = (j : ℕ) + 1 + 1) ↔ ((i : ℕ) = (j : ℕ) + 1) := by omega
  have hpow : (-1 : R) ^ ((i : ℕ) + 1) * b = (-1 : R) ^ (i : ℕ) * (-b) := by
    rw [pow_succ, mul_neg_one, neg_mul, mul_neg]
  simp only [hanti, hblk, hsup, hsub, hpow]

/-- Deleting the first two rows and columns `0` and `1` of $\mathcal{M}_{2t+2}(a, b)$ yields
$\mathcal{F}_{2t}(a, b)$. -/
theorem submatrixM_succ_inner_eq_skewCentroF {R : Type*} [Ring R] (t : ℕ) (a b : R) :
    (submatrixM (t + 1) a b).submatrix
      (fun i : Fin (2 * t) ↦ ⟨(i : ℕ) + 2, by omega⟩)
      (fun i : Fin (2 * t) ↦ ⟨(i : ℕ) + 2, by omega⟩) = skewCentroF t a b := by
  ext i j
  simp only [Matrix.submatrix_apply, submatrixM_apply, Fin.val_castLE, skewCentroF_apply_val]
  have hanti : ((i : ℕ) + 2 + ((j : ℕ) + 2) + 1 = 2 * (t + 2)) ↔
      ((i : ℕ) + (j : ℕ) + 1 = 2 * t) := by omega
  have hblk : (((i : ℕ) + 2 < t + 2) ↔ ((j : ℕ) + 2 < t + 2)) ↔
      (((i : ℕ) < t) ↔ ((j : ℕ) < t)) := by omega
  have hsup : ((j : ℕ) + 2 = (i : ℕ) + 2 + 1) ↔ ((j : ℕ) = (i : ℕ) + 1) := by omega
  have hsub : ((i : ℕ) + 2 = (j : ℕ) + 2 + 1) ↔ ((i : ℕ) = (j : ℕ) + 1) := by omega
  have hpow : (-1 : R) ^ ((i : ℕ) + 2) * b = (-1 : R) ^ (i : ℕ) * b := by
    rw [pow_add, neg_one_sq, mul_one]
  simp only [hanti, hblk, hsup, hsub, hpow]

private lemma pfaffian_skewCentroF_zero_a_sq {R : Type*} [CommRing R] :
    ∀ (m : ℕ) (b : R), (skewCentroF m 0 b).pfaffian ^ 2 = (b ^ 2) ^ m
  | 0, b => by simp
  | m + 1, b => by
    let j₁ : Fin (2 * m + 1) := Fin.last (2 * m)
    have hsum : (skewCentroF (m + 1) 0 b).pfaffian =
        b * (skewCentroF m 0 (-b)).pfaffian := by
      rw [Matrix.pfaffian_succ, Finset.sum_eq_single j₁]
      · have hpow : (-1 : R) ^ (j₁ : ℕ) = 1 := by
          change (-1 : R) ^ (2 * m) = 1
          rw [pow_mul, neg_one_sq, one_pow]
        have hentry : skewCentroF (m + 1) 0 b 0 j₁.succ = b := by
          rw [skewCentroF_apply_val]
          have hanti : ((0 : Fin (2 * (m + 1))) : ℕ) + (j₁.succ : ℕ) + 1 = 2 * (m + 1) := by
            simp only [j₁, Fin.val_zero, Fin.val_succ, Fin.val_last]; omega
          rw [ite_eq_left hanti]
          simp
        have hsub : (skewCentroF (m + 1) 0 b).submatrix
            (Fin.succ ∘ j₁.succAbove) (Fin.succ ∘ j₁.succAbove) =
            skewCentroF m 0 (-b) := by
          rw [← skewCentroG_eq_skewCentroF_neg, ← skewCentroF_succ_inner_eq_skewCentroG]
          congr 1 <;> ext r <;> simp [j₁, Fin.succAbove_last]
        rw [hpow, one_mul, hentry, hsub]
      · intro j _ hj
        have hentry : skewCentroF (m + 1) 0 b 0 j.succ = 0 := by
          rw [skewCentroF_apply_val]
          have hj_lt : (j : ℕ) < 2 * m := by
            have := j.isLt
            have hne : (j : ℕ) ≠ 2 * m := fun h ↦ hj (Fin.ext h)
            omega
          have hanti : ((0 : Fin (2 * (m + 1))) : ℕ) + (j.succ : ℕ) + 1 ≠ 2 * (m + 1) := by
            simp only [Fin.val_zero, Fin.val_succ]; omega
          rw [ite_eq_right hanti]
          split_ifs <;> simp
        rw [hentry, mul_zero, zero_mul]
      · simp
    rw [hsum, mul_pow, pfaffian_skewCentroF_zero_a_sq m (-b), neg_sq]
    ring

private lemma neg_one_pow_mul_det_reversal {R : Type*} [CommRing R] (m : ℕ) :
    (-1 : R) ^ m * (PaperLib.Matrix.reversal (2 * m) R).det = 1 := by
  let E : Matrix (Fin (2 * m)) (Fin (2 * m)) R := skewCentroF m 0 1
  let J : Matrix (Fin (2 * m)) (Fin (2 * m)) R := PaperLib.Matrix.reversal (2 * m) R
  have hE_sq : E.pfaffian ^ 2 = 1 := by
    simpa [E] using pfaffian_skewCentroF_zero_a_sq m (1 : R)
  have hskew : (-1 : R) • (Jᵀ * E * J) = E := by
    rw [PaperLib.Matrix.reversal_transpose, neg_one_smul]
    exact (isSkewCentrosymmetric_def E).mp (isSkewCentrosymmetric_skewCentroF m 0 1)
  have hpf := congrArg Matrix.pfaffian hskew
  rw [Matrix.pfaffian_smul,
    Matrix.pfaffian_transpose_mul_mul (transpose_skewCentroF 0 1) (skewCentroF_apply_self 0 1) J]
    at hpf
  calc
    (-1 : R) ^ m * J.det
        = (-1 : R) ^ m * J.det * E.pfaffian ^ 2 := by rw [hE_sq, mul_one]
    _ = ((-1 : R) ^ m * (J.det * E.pfaffian)) * E.pfaffian := by ring
    _ = E.pfaffian * E.pfaffian := by rw [hpf]
    _ = E.pfaffian ^ 2 := (sq E.pfaffian).symm
    _ = 1 := hE_sq

/-- Skew-centrosymmetric reversal $B \mapsto -(J B J)$ preserves the Pfaffian of every alternating
$2m \times 2m$ matrix $B$ over any commutative ring. -/
theorem pfaffian_neg_reversal_mul_mul {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : Bᵀ = -B) (hd : ∀ i, B i i = 0) :
    (-(PaperLib.Matrix.reversal (2 * m) R * B *
      PaperLib.Matrix.reversal (2 * m) R)).pfaffian = B.pfaffian := by
  let J : Matrix (Fin (2 * m)) (Fin (2 * m)) R := PaperLib.Matrix.reversal (2 * m) R
  have hrew : -(J * B * J) = (-1 : R) • (Jᵀ * B * J) := by
    rw [PaperLib.Matrix.reversal_transpose, neg_one_smul]
  rw [hrew, Matrix.pfaffian_smul, Matrix.pfaffian_transpose_mul_mul hB hd J, ← mul_assoc,
    neg_one_pow_mul_det_reversal, one_mul]

/-- First-row Pfaffian expansion for $\mathcal{M}_{2t+2}(a, b)$:
$\mathrm{Pf}(\mathcal{M}_{2t+2}(a, b)) = a\,\mathrm{Pf}(\mathcal{F}_{2t}(a, b))$ for all
$t \in \mathbb{N}$ over any commutative ring. -/
theorem pfaffian_submatrixM_succ {R : Type*} [CommRing R] (t : ℕ) (a b : R) :
    (submatrixM (t + 1) a b).pfaffian = a * (skewCentroF t a b).pfaffian := by
  rw [Matrix.pfaffian_succ, Finset.sum_eq_single 0]
  · have hentry : submatrixM (t + 1) a b 0 (0 : Fin (2 * t + 1)).succ = a := by
      rw [submatrixM_apply, skewCentroF_apply_val]
      have h0 : ((Fin.castLE (by omega) (0 : Fin (2 * (t + 1))) :
        Fin (2 * (t + 2))) : ℕ) = 0 := rfl
      have h1 : ((Fin.castLE (by omega) (0 : Fin (2 * t + 1)).succ : Fin (2 * (t + 2))) : ℕ) =
          1 := rfl
      split_ifs <;> try omega
      rfl
    have hsub : (submatrixM (t + 1) a b).submatrix
        (Fin.succ ∘ (0 : Fin (2 * t + 1)).succAbove)
        (Fin.succ ∘ (0 : Fin (2 * t + 1)).succAbove) = skewCentroF t a b :=
      submatrixM_succ_inner_eq_skewCentroF t a b
    simp only [Fin.val_zero, pow_zero, one_mul, hentry, hsub]
  · intro j _ hj
    have hentry : submatrixM (t + 1) a b 0 j.succ = 0 := by
      rw [submatrixM_apply, skewCentroF_apply_val]
      have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      have hj_lt : (j : ℕ) < 2 * t + 1 := j.isLt
      have h0 : ((Fin.castLE (by omega) (0 : Fin (2 * (t + 1))) :
        Fin (2 * (t + 2))) : ℕ) = 0 := rfl
      have hjs : ((Fin.castLE (by omega) j.succ : Fin (2 * (t + 2))) : ℕ) = (j : ℕ) + 1 := rfl
      split_ifs <;> try omega
      rfl
    rw [hentry, mul_zero, zero_mul]
  · simp

/-- Bordered Pfaffian expansion for $\mathcal{F}_{2t+4}(a, b)$: for all $t \in \mathbb{N}$,
$\mathrm{Pf}(\mathcal{F}_{2t+4}(a, b)) = b\,\mathrm{Pf}(\mathcal{G}_{2t+2}(a, b)) +
a\,\mathrm{Pf}(\mathcal{M}_{2t+2}(a, b))$. -/
theorem pfaffian_skewCentroF_add_two {R : Type*} [CommRing R] (t : ℕ) (a b : R) :
    (skewCentroF (t + 2) a b).pfaffian =
      b * (skewCentroG (t + 1) a b).pfaffian + a * (submatrixM (t + 1) a b).pfaffian := by
  rw [Matrix.pfaffian_succ (t + 1) (skewCentroF (t + 2) a b)]
  let j₀ : Fin (2 * (t + 1) + 1) := 0
  let j₁ : Fin (2 * (t + 1) + 1) := Fin.last (2 * (t + 1))
  have hj₀₁ : j₀ ≠ j₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [j₀, j₁, Fin.val_zero, Fin.val_last] at hv
    omega
  rw [Fintype.sum_eq_add j₀ j₁ hj₀₁]
  · have hentry₀ : skewCentroF (t + 2) a b 0 j₀.succ = a := by
      rw [skewCentroF_apply_val]
      have h0 : ((0 : Fin (2 * (t + 2))) : ℕ) = 0 := rfl
      have h1 : (j₀.succ : ℕ) = 1 := rfl
      split_ifs <;> try omega
      rfl
    have hsub₀ : (skewCentroF (t + 2) a b).submatrix
        (Fin.succ ∘ j₀.succAbove) (Fin.succ ∘ j₀.succAbove) =
        -(PaperLib.Matrix.reversal (2 * (t + 1)) R * submatrixM (t + 1) a b *
          PaperLib.Matrix.reversal (2 * (t + 1)) R) := by
      ext r s
      simp only [j₀, Matrix.submatrix_apply, Function.comp_apply, Fin.succAbove_zero,
        Matrix.neg_apply, PaperLib.Matrix.mul_reversal_apply, PaperLib.Matrix.reversal_mul_apply,
        submatrixM_apply]
      have hr : (Fin.castLE (by omega) r.rev : Fin (2 * (t + 2))).rev = r.succ.succ := by
        ext
        simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ]
        have := r.isLt
        omega
      have hs : (Fin.castLE (by omega) s.rev : Fin (2 * (t + 2))).rev = s.succ.succ := by
        ext
        simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ]
        have := s.isLt
        omega
      have hrev := isSkewCentrosymmetric_iff_apply_rev.mp
        (isSkewCentrosymmetric_skewCentroF (t + 2) a b)
        (Fin.castLE (by omega) r.rev) (Fin.castLE (by omega) s.rev)
      rw [hr, hs] at hrev
      exact hrev
    have hpf₀ : ((skewCentroF (t + 2) a b).submatrix
        (Fin.succ ∘ j₀.succAbove) (Fin.succ ∘ j₀.succAbove)).pfaffian =
        (submatrixM (t + 1) a b).pfaffian := by
      rw [hsub₀,
        pfaffian_neg_reversal_mul_mul (transpose_submatrixM a b) (submatrixM_apply_self a b)]
    have hpow₁ : (-1 : R) ^ (j₁ : ℕ) = 1 := by
      change (-1 : R) ^ (2 * (t + 1)) = 1
      rw [pow_mul, neg_one_sq, one_pow]
    have hentry₁ : skewCentroF (t + 2) a b 0 j₁.succ = b := by
      rw [skewCentroF_apply_val]
      have hanti : ((0 : Fin (2 * (t + 2))) : ℕ) + (j₁.succ : ℕ) + 1 = 2 * (t + 2) := by
        simp only [j₁, Fin.val_zero, Fin.val_succ, Fin.val_last]; omega
      rw [ite_eq_left hanti]
      simp
    have hsub₁ : (skewCentroF (t + 2) a b).submatrix
        (Fin.succ ∘ j₁.succAbove) (Fin.succ ∘ j₁.succAbove) = skewCentroG (t + 1) a b := by
      rw [← skewCentroF_succ_inner_eq_skewCentroG]
      congr 1 <;> ext r <;> simp [j₁, Fin.succAbove_last]
    simp only [j₀, Fin.val_zero, pow_zero, one_mul, hentry₀, hpf₀, hpow₁, hentry₁, hsub₁]
    ring
  · rintro j ⟨hj₀, hj₁⟩
    have hentry : skewCentroF (t + 2) a b 0 j.succ = 0 := by
      rw [skewCentroF_apply_val]
      have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj₀ (Fin.ext h)
      have hj_lt : (j : ℕ) < 2 * (t + 1) := by
        have := j.isLt
        have hne : (j : ℕ) ≠ 2 * (t + 1) := fun h ↦ hj₁ (Fin.ext h)
        omega
      have h0 : ((0 : Fin (2 * (t + 2))) : ℕ) = 0 := rfl
      have hjs : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
      split_ifs <;> try omega
      rfl
    rw [hentry, mul_zero, zero_mul]

/-! ### Coupled Recurrence Evaluation, Cayley Consequences, and Decoupled Recurrence -/

/-- Over any commutative ring, the Pfaffian of $\mathcal{F}_{2k}(a, b)$ equals the coupled
second-order recurrence term $f_k(a, b)$ for all $k \in \mathbb{N}$. -/
theorem pfaffian_skewCentroF {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF k a b).pfaffian = recF a b (k : ℤ) := by
  induction k using Nat.twoStepInduction generalizing b with
  | zero => simp
  | one => simp [pfaffian_skewCentroF_one]
  | more t ih0 ih1 =>
    rw [pfaffian_skewCentroF_add_two, pfaffian_submatrixM_succ, skewCentroG_eq_skewCentroF_neg,
      ih1 (-b), ih0 b, ← recG_eq_recF_neg, recF_natCast_add_two]
    ring

/-- Over any commutative ring, the Pfaffian of the companion matrix $\mathcal{G}_{2k}(a, b)$ equals
the coupled second-order recurrence term $g_k(a, b)$ for all $k \in \mathbb{N}$. -/
theorem pfaffian_skewCentroG {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroG k a b).pfaffian = recG a b (k : ℤ) := by
  rw [skewCentroG_eq_skewCentroF_neg, pfaffian_skewCentroF, recG_eq_recF_neg]

/-- Coupled recurrence directly relating the Pfaffians of $\mathcal{F}_{2k+4}$,
$\mathcal{G}_{2k+2}$, and $\mathcal{F}_{2k}$. -/
theorem pfaffian_skewCentroF_coupled_rec {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF (k + 2) a b).pfaffian =
      b * (skewCentroG (k + 1) a b).pfaffian + a ^ 2 * (skewCentroF k a b).pfaffian := by
  rw [pfaffian_skewCentroF_add_two, pfaffian_submatrixM_succ]
  ring

/-- Coupled recurrence directly relating the Pfaffians of $\mathcal{G}_{2k+4}$,
$\mathcal{F}_{2k+2}$, and $\mathcal{G}_{2k}$. -/
theorem pfaffian_skewCentroG_coupled_rec {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroG (k + 2) a b).pfaffian =
      -b * (skewCentroF (k + 1) a b).pfaffian + a ^ 2 * (skewCentroG k a b).pfaffian := by
  rw [pfaffian_skewCentroG, pfaffian_skewCentroF, pfaffian_skewCentroG, recG_natCast_add_two]

/-- By Cayley's determinant-square identity, $\det(\mathcal{F}_{2k}(a, b)) = f_k(a, b)^2$ for all
$k \in \mathbb{N}$ over any commutative ring. -/
theorem det_skewCentroF_eq_recF_sq {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF k a b).det = recF a b (k : ℤ) ^ 2 := by
  rw [← Matrix.pfaffian_sq_eq_det (transpose_skewCentroF a b) (skewCentroF_apply_self a b),
    pfaffian_skewCentroF]

/-- By Cayley's determinant-square identity, $\det(\mathcal{G}_{2k}(a, b)) = g_k(a, b)^2$ for all
$k \in \mathbb{N}$ over any commutative ring. -/
theorem det_skewCentroG_eq_recG_sq {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroG k a b).det = recG a b (k : ℤ) ^ 2 := by
  rw [← Matrix.pfaffian_sq_eq_det (transpose_skewCentroG a b) (skewCentroG_apply_self a b),
    pfaffian_skewCentroG]

/-- Decoupled alternating-sign second-order recurrence for $f_k(a, b)$: for every $k \ge 1$,
$f_k(a, b) = (-1)^{k-1} b f_{k-1}(a, b) + a^2 f_{k-2}(a, b)$ (with $f_{-1} = 0$ and $f_0 = 1$). -/
theorem recF_eq_signed_rec {R : Type*} [CommRing R] (a b : R) {k : ℕ} (hk : 1 ≤ k) :
    recF a b (k : ℤ) =
      (-1 : R) ^ (k - 1) * b * recF a b ((k : ℤ) - 1) + a ^ 2 * recF a b ((k : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [recF_rec a b (by omega), hsub, Nat.add_sub_cancel, recG_natCast_eq_neg_one_pow_mul_recF]
  ring

/-- Decoupled alternating-sign three-term recurrence for the Pfaffian of $\mathcal{F}_{2k}(a, b)$
for all $k \ge 2$. -/
theorem pfaffian_skewCentroF_rec {R : Type*} [CommRing R] (a b : R) {k : ℕ} (hk : 2 ≤ k) :
    (skewCentroF k a b).pfaffian =
      (-1 : R) ^ (k - 1) * b * (skewCentroF (k - 1) a b).pfaffian +
        a ^ 2 * (skewCentroF (k - 2) a b).pfaffian := by
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  rw [pfaffian_skewCentroF, pfaffian_skewCentroF, pfaffian_skewCentroF, hk1, hk2]
  exact recF_eq_signed_rec a b (by omega)

/-- Witness for the initial-value discrepancy in the printed decoupled recurrence when $f_1 = 1$ is
written in place of $f_0 = 1$: at $(a, b) = (1, 2)$ over $\mathbb{Z}$, both $f_1(1, 2)$ and
$\mathrm{Pf}(\mathcal{F}_2(1, 2))$ equal $2 \neq 1$. -/
theorem erratum_cor1_f_one_ne_one :
    recF (1 : ℤ) 2 1 = 2 ∧ (skewCentroF 1 (1 : ℤ) 2).pfaffian = 2 ∧ (2 : ℤ) ≠ 1 :=
  ⟨recF_one 1 2, pfaffian_skewCentroF_one 1 2, by decide⟩

/-- No integer sequence $h : \mathbb{Z} \to \mathbb{Z}$ can satisfy $h(-1) = 0$, $h(1) = 1$, and
the decoupled recurrence $h(k) = (-1)^{k-1} \cdot 2 h(k - 1) + 1^2 h(k - 2)$ for all $k \ge 1$,
because setting $k = 1$ forces $1 = 2 h(0)$ in $\mathbb{Z}$. -/
theorem erratum_cor1_no_seq_with_f_one_eq_one :
    ¬ ∃ h : ℤ → ℤ, h (-1) = 0 ∧ h 1 = 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        h (k : ℤ) = (-1 : ℤ) ^ (k - 1) * 2 * h ((k : ℤ) - 1) + 1 ^ 2 * h ((k : ℤ) - 2) := by
  rintro ⟨h, hm1, h1, hrec⟩
  have hk1 := hrec 1 le_rfl
  norm_num [hm1, h1] at hk1
  omega

/-! ### Exact Lucas-Sequence Bridge -/

/-- Periodic mod-$4$ sign law for $(-1)^{\lfloor k / 2 \rfloor}$: equal to $1$ when
$k \equiv 0, 1 \pmod{4}$ and $-1$ when $k \equiv 2, 3 \pmod{4}$. -/
theorem neg_one_pow_div_two_eq_ite {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ (k / 2) = if k % 4 = 0 ∨ k % 4 = 1 then 1 else -1 := by
  have hdiv : k / 2 = 2 * (k / 4) + (k % 4) / 2 := by omega
  rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h]

/-- Exact closed-form bridge between the coupled sequence $f_k(a, b)$ and the two-parameter Lucas
sequence of the first kind: $f_k(a, b) = (-1)^{\lfloor k / 2 \rfloor} U_{k+1}(b, a^2)$ for all
$k \in \mathbb{N}$ over any commutative ring. -/
theorem recF_eq_signed_lucasU {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    recF a b (k : ℤ) = (-1 : R) ^ (k / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hrec := recF_eq_signed_rec a b (k := k + 2) (by omega)
    have hsub1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
    have hsub2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [hsub1, hsub2, show k + 2 - 1 = k + 1 by omega] at hrec
    have hdiv2 : (k + 2) / 2 = k / 2 + 1 := by omega
    have hsgn : (-1 : R) ^ (k + 1) * (-1 : R) ^ ((k + 1) / 2) = -((-1 : R) ^ (k / 2)) := by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hd : (2 * m + 1) / 2 = m := by omega
        have hd0 : (2 * m) / 2 = m := by omega
        rw [hd, hd0, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
      · have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hd0 : (2 * m + 1) / 2 = m := by omega
        have hev : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
        rw [hd, hd0, hev, one_mul, pow_succ, mul_neg, mul_one]
    rw [hrec, ih1, ih0, hdiv2, pow_succ (-1 : R) (k / 2), mul_neg, mul_one,
      show k + 2 + 1 = (k + 1) + 2 by omega, LinearRecurrence.lucasU_add_two b (a ^ 2) (k + 1)]
    calc
      (-1 : R) ^ (k + 1) * b *
            ((-1 : R) ^ ((k + 1) / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1 + 1)) +
          a ^ 2 * ((-1 : R) ^ (k / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1))
          = ((-1 : R) ^ (k + 1) * (-1 : R) ^ ((k + 1) / 2)) *
              (b * LinearRecurrence.lucasU b (a ^ 2) (k + 1 + 1)) +
              a ^ 2 * ((-1 : R) ^ (k / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1)) := by ring
      _ = -((-1 : R) ^ (k / 2)) *
            (b * LinearRecurrence.lucasU b (a ^ 2) (k + 1 + 1) -
              a ^ 2 * LinearRecurrence.lucasU b (a ^ 2) (k + 1)) := by
          rw [hsgn]; ring

/-- Companion Lucas-sequence formula $g_k(a, b) = (-1)^{\lfloor (k + 1) / 2 \rfloor} U_{k+1}(b,
a^2)$ for all $k \in \mathbb{N}$ over any commutative ring. -/
theorem recG_eq_signed_lucasU {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    recG a b (k : ℤ) =
      (-1 : R) ^ ((k + 1) / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1) := by
  rw [recG_natCast_eq_neg_one_pow_mul_recF, recF_eq_signed_lucasU, ← mul_assoc]
  congr 1
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hd0 : (2 * m) / 2 = m := by omega
    have hd1 : (2 * m + 1) / 2 = m := by omega
    rw [hd0, hd1, pow_mul, neg_one_sq, one_pow, one_mul]
  · have hd0 : (2 * m + 1) / 2 = m := by omega
    have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hd0, hd1, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, pow_succ,
      neg_one_mul, mul_neg, mul_one]

/-- Exact Lucas-sequence formula for the Pfaffian of $\mathcal{F}_{2k}(a, b)$:
$\mathrm{Pf}(\mathcal{F}_{2k}(a, b)) = (-1)^{\lfloor k / 2 \rfloor} U_{k+1}(b, a^2)$. -/
theorem pfaffian_skewCentroF_eq_signed_lucasU {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF k a b).pfaffian =
      (-1 : R) ^ (k / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1) := by
  rw [pfaffian_skewCentroF, recF_eq_signed_lucasU]

/-- Exact Lucas-sequence formula for the Pfaffian of the companion matrix $\mathcal{G}_{2k}(a, b)$:
$\mathrm{Pf}(\mathcal{G}_{2k}(a, b)) = (-1)^{\lfloor (k + 1) / 2 \rfloor} U_{k+1}(b, a^2)$. -/
theorem pfaffian_skewCentroG_eq_signed_lucasU {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroG k a b).pfaffian =
      (-1 : R) ^ ((k + 1) / 2) * LinearRecurrence.lucasU b (a ^ 2) (k + 1) := by
  rw [pfaffian_skewCentroG, recG_eq_signed_lucasU]

/-- Exact Lucas-sequence formula for the determinant of $\mathcal{F}_{2k}(a, b)$:
$\det(\mathcal{F}_{2k}(a, b)) = U_{k+1}(b, a^2)^2$ for all $k \in \mathbb{N}$ over any commutative
ring. -/
theorem det_skewCentroF_eq_lucasU_sq {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF k a b).det = LinearRecurrence.lucasU b (a ^ 2) (k + 1) ^ 2 := by
  rw [det_skewCentroF_eq_recF_sq, recF_eq_signed_lucasU, mul_pow, ← pow_mul,
    mul_comm (k / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Exact Lucas-sequence formula for the determinant of the companion matrix $\mathcal{G}_{2k}(a,
b)$: $\det(\mathcal{G}_{2k}(a, b)) = U_{k+1}(b, a^2)^2$ for all $k \in \mathbb{N}$ over any
commutative ring. -/
theorem det_skewCentroG_eq_lucasU_sq {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroG k a b).det = LinearRecurrence.lucasU b (a ^ 2) (k + 1) ^ 2 := by
  rw [det_skewCentroG_eq_recG_sq, recG_eq_signed_lucasU, mul_pow, ← pow_mul,
    mul_comm ((k + 1) / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul]

end Papers.arxiv_1606_03447
