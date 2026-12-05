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

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Papers.arxiv_1606_03447.Tridiagonal

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Block Determinant Reduction, Parity Diagonalization, and Final Formulas

Block determinant reduction of $\mathcal{F}_{2k}(a, b)$ to the $2$-tridiagonal matrix
$\mathcal{T}_k(a, b)$, parity-permutation block diagonalization of $\mathcal{T}_k(a, b)$, final
closed-form $\det(\mathcal{F}_{2k})$ formulas in terms of $w_i(a, b)$, and Section 3 formalization
notes for Fatih Yilmaz, Tomohiro Sogabe, and Emrullah Kirklar, *On Pfaffian and determinant of one
type of skew centrosymmetric matrices* (`arXiv:1606.03447v1`, `main.tex`).

## Main declarations

- **Block determinant reduction (Section 3)**:
  - `Papers.arxiv_1606_03447.det_skewCentroF_eq_det_sub_blocks`,
    `Papers.arxiv_1606_03447.det_skewCentroF_eq_det_blockA_sq_add_smul`: reduction of
    $\det(\mathcal{F}_{2k})$ to $\det(A_k^2 + b^2 I_k)$ via
    `Matrix.det_fromBlocks_of_commute_left`.
  - `Papers.arxiv_1606_03447.blockA_sq_add_smul_one_eq_twoTridiagT`,
    `Papers.arxiv_1606_03447.det_skewCentroF_eq_det_twoTridiagT`: identification
    $A_k^2 + b^2 I_k = \mathcal{T}_k$ and $\det(\mathcal{F}_{2k}) = \det(\mathcal{T}_k)$ for
    $k = 0$ and $k \ge 2$.
  - `Papers.arxiv_1606_03447.det_skewCentroF_one`,
    `Papers.arxiv_1606_03447.erratum_sec3_det_skewCentroF_one_ne_det_twoTridiagT`: exact
    $k = 1$ determinant $b^2$ and counterexample to $\det(\mathcal{F}_2) = \det(\mathcal{T}_1)$.
- **Parity block-diagonalization**:
  - `Papers.arxiv_1606_03447.paritySplitEquiv`, `Papers.arxiv_1606_03447.parityPerm`,
    `Papers.arxiv_1606_03447.parityPermMatrix`: parity index splitting and permutation matrix
    conjugating $\mathcal{T}_k$ to $\mathrm{diag}(H_m, K_{m+1})$ (odd $k = 2 m + 1$) and
    $\mathrm{diag}(N_m, Q_m)$ (even $k = 2 m$).
  - `Papers.arxiv_1606_03447.submatrix_paritySplitEquiv_odd`,
    `Papers.arxiv_1606_03447.parityPermMatrix_mul_twoTridiagT_odd`,
    `Papers.arxiv_1606_03447.submatrix_paritySplitEquiv_even`,
    `Papers.arxiv_1606_03447.parityPermMatrix_mul_twoTridiagT_even`: block-diagonal
    conjugation identities.
  - `Papers.arxiv_1606_03447.det_twoTridiagT_odd`,
    `Papers.arxiv_1606_03447.det_twoTridiagT_even`,
    `Papers.arxiv_1606_03447.det_twoTridiagT_even_sq`,
    `Papers.arxiv_1606_03447.det_skewCentroF_odd_eq_mul_det`,
    `Papers.arxiv_1606_03447.det_skewCentroF_even_eq_mul_det`,
    `Papers.arxiv_1606_03447.det_skewCentroF_even_eq_sq_det`: determinant factorizations.
  - `Papers.arxiv_1606_03447.erratum_sec3_perm_matrix_F_ne_blockDiag`: counterexample at
    $k = 4$ showing $P^T \mathcal{F}_4 P$ cannot equal $\mathrm{diag}(N_2, Q_2)$.
- **Final Section 3 `recW` formulas**:
  - `Papers.arxiv_1606_03447.det_skewCentroF_two_mul_add_one_eq_recW`,
    `Papers.arxiv_1606_03447.det_skewCentroF_of_odd_eq_recW`,
    `Papers.arxiv_1606_03447.det_skewCentroF_three`,
    `Papers.arxiv_1606_03447.det_skewCentroF_two_mul_eq_recW`,
    `Papers.arxiv_1606_03447.det_skewCentroF_of_even_eq_recW`,
    `Papers.arxiv_1606_03447.erratum_sec3_det_skewCentroF_three_ne_formula`.

## Source correspondence

- Section 3, block reduction (`main.tex`, lines 267–291): `det_skewCentroF_eq_det_sub_blocks`,
  `det_skewCentroF_eq_det_blockA_sq_add_smul`, `blockA_sq_add_smul_one_eq_twoTridiagT`,
  `det_skewCentroF_eq_det_twoTridiagT`, `det_skewCentroF_one`,
  `erratum_sec3_det_skewCentroF_one_ne_det_twoTridiagT`.
- Section 3, parity diagonalization (`main.tex`, lines 293–377): `paritySplitEquiv`, `parityPerm`,
  `parityPermMatrix`, `submatrix_paritySplitEquiv_odd`, `parityPermMatrix_mul_twoTridiagT_odd`,
  `submatrix_paritySplitEquiv_even`, `parityPermMatrix_mul_twoTridiagT_even`,
  `det_twoTridiagT_odd`, `det_twoTridiagT_even`, `det_twoTridiagT_even_sq`,
  `det_skewCentroF_odd_eq_mul_det`, `det_skewCentroF_even_eq_mul_det`,
  `det_skewCentroF_even_eq_sq_det`, `erratum_sec3_perm_matrix_F_ne_blockDiag`.
- Section 3, final formulas (`main.tex`, lines 420–433):
  `det_skewCentroF_two_mul_add_one_eq_recW`, `det_skewCentroF_of_odd_eq_recW`,
  `det_skewCentroF_three`, `det_skewCentroF_two_mul_eq_recW`,
  `det_skewCentroF_of_even_eq_recW`, `erratum_sec3_det_skewCentroF_three_ne_formula`.

## Formalization notes

1. **Boundary case $k = 1$ in $\det(\mathcal{F}_{2k}) = \det(\mathcal{T}_k)$ (`main.tex`,
   line 281)**: `blockA_sq_add_smul_one_eq_twoTridiagT` holds for $k = 0$ and all $k \ge 2$, but
   at $k = 1$, $A_1^2 = 0 \neq (-a^2)$, so $\det(\mathcal{F}_2) = b^2$ (`det_skewCentroF_one`)
   whereas $\det(\mathcal{T}_1) = -a^2 + b^2$
   (`erratum_sec3_det_skewCentroF_one_ne_det_twoTridiagT`).
2. **Matrix symbol typo in block diagonalization (`main.tex`, lines 323 and 365)**: both
   displays print $P^T \mathcal{F}_k P$ instead of $P^T \mathcal{T}_k P$ for the block-diagonalized
   matrix. At $k = 4$, `skewCentroF 2 (1 : ℤ) 0` has diagonal `0` while
   `blockDiagFin (tridiagN 2 1 0) (tridiagQ 2 1 0)` has `(0, 0)` entry `-2`, so no permutation
   conjugates `skewCentroF 2 1 0` to `blockDiagFin (tridiagN 2 1 0) (tridiagQ 2 1 0)`
   (`erratum_sec3_perm_matrix_F_ne_blockDiag`).
3. **Odd boundary cases $k = 1, 3$ in the final $\det(\mathcal{F}_{2k})$ `recW` formula
   (`main.tex`, lines 424–428)**: the general odd-$k$ formula holds for odd $k \ge 5$
   (`det_skewCentroF_of_odd_eq_recW`), whereas $k = 1$ gives $b^2$ (`det_skewCentroF_one`) and
   $k = 3$ gives $w_1 ((-a^2 + b^2)^2 - a^4)$ (`det_skewCentroF_three`); at $k = 3$,
   $(a, b) = (1, 1)$ over $\mathbb{Z}$, $\det(\mathcal{F}_6) = 1 \neq 0$
   (`erratum_sec3_det_skewCentroF_three_ne_formula`).
-/

public section

namespace Papers.arxiv_1606_03447

open scoped Matrix

/-! ### Section 3: Block Determinant Reduction of $\mathcal{F}_{2k}$ to $\mathcal{T}_k$ -/

/-- Block determinant reduction of `skewCentroF k a b` via commutation of `blockA k a` and
`((-1 : R) ^ k) • blockB k b`. -/
theorem det_skewCentroF_eq_det_sub_blocks {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF k a b).det =
      (blockA k a * blockA k a - blockB k b * (((-1 : R) ^ k) • blockB k b)).det := by
  rw [skewCentroF_def, Matrix.evenBlockMatrix_det,
    Matrix.det_fromBlocks_of_commute_left (commute_blockA_smul_blockB k a b),
    Matrix.smul_mul, Matrix.mul_smul]

/-- Reduction of `(skewCentroF k a b).det` to `(blockA k a * blockA k a + b ^ 2 • 1).det`. -/
theorem det_skewCentroF_eq_det_blockA_sq_add_smul {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (skewCentroF k a b).det =
      (blockA k a * blockA k a + b ^ 2 • (1 : Matrix (Fin k) (Fin k) R)).det := by
  rw [det_skewCentroF_eq_det_sub_blocks, blockB_mul_smul_neg_one_pow_blockB, neg_smul,
    sub_neg_eq_add]

/-- For $k = 0$ or $k \ge 2$, $A_k(a)^2 + b^2 I_k = \mathcal{T}_k(a, b)$. -/
theorem blockA_sq_add_smul_one_eq_twoTridiagT {R : Type*} [Ring R] {k : ℕ}
    (hk : k = 0 ∨ 2 ≤ k) (a b : R) :
    blockA k a * blockA k a + b ^ 2 • (1 : Matrix (Fin k) (Fin k) R) = twoTridiagT k a b := by
  rcases hk with rfl | hk2
  · ext i
    exact Fin.elim0 i
  · ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      twoTridiagT_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hterm : ∀ x : Fin k, blockA k a i x * blockA k a x i =
          (if (x : ℕ) = (i : ℕ) + 1 then -a ^ 2 else 0) +
            (if (i : ℕ) = (x : ℕ) + 1 then -a ^ 2 else 0) := fun x ↦ by
        simp only [blockA_apply]
        split_ifs <;> first | (exfalso; omega) | simp [sq]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ x : Fin k, if (x : ℕ) = (i : ℕ) + 1 then -a ^ 2 else 0) =
          if (i : ℕ) + 1 = k then 0 else -a ^ 2 := by
        by_cases hik : (i : ℕ) + 1 = k
        · simp only [hik, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
        · have hx : (i : ℕ) + 1 < k := by omega
          simp only [hik, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hx⟩]
          · simp
          · intro x _ hne
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
      have h2 : (∑ x : Fin k, if (i : ℕ) = (x : ℕ) + 1 then -a ^ 2 else 0) =
          if (i : ℕ) = 0 then 0 else -a ^ 2 := by
        by_cases hi0 : (i : ℕ) = 0
        · simp only [hi0, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega
        · have hx : (i : ℕ) - 1 < k := by omega
          simp only [hi0, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, hx⟩]
          · have hi_eq : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
            simp [hi_eq]
          · intro x _ hne
            have hne' : (x : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ hne (Fin.ext h)
            exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hne'
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2]
      by_cases hi0 : (i : ℕ) = 0 <;> by_cases hik : (i : ℕ) + 1 = k <;>
        simp [hi0, hik, two_mul] <;> omega
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]
      by_cases hji2 : (j : ℕ) = (i : ℕ) + 2
      · have hx : (i : ℕ) + 1 < k := by omega
        simp only [hji2, true_or, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hx⟩]
        · simp [blockA_apply, show (j : ℕ) = (i : ℕ) + 1 + 1 by omega, sq]
        · intro x _ hne
          have hx' : (x : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
          simp only [blockA_apply]
          split_ifs <;> first | (exfalso; omega) | simp
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · by_cases hij2 : (i : ℕ) = (j : ℕ) + 2
        · have hx : (j : ℕ) + 1 < k := by omega
          simp only [hij2, or_true, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hx⟩]
          · have hnot2 : (j : ℕ) ≠ (j : ℕ) + 1 + 1 := by omega
            have heq1 : (i : ℕ) = (j : ℕ) + 1 + 1 := by omega
            simp [blockA_apply, hnot2, heq1, sq]
          · intro x _ hne
            have hx' : (x : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
            simp only [blockA_apply]
            split_ifs <;> first | (exfalso; omega) | simp
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · simp only [hji2, hij2, or_self, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ ↦ by
            have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
            simp only [blockA_apply]
            split_ifs <;> first | (exfalso; omega) | simp

/-- For $k = 0$ or $k \ge 2$, $\det(\mathcal{F}_{2k}(a, b)) = \det(\mathcal{T}_k(a, b))$. -/
theorem det_skewCentroF_eq_det_twoTridiagT {R : Type*} [CommRing R] {k : ℕ}
    (hk : k = 0 ∨ 2 ≤ k) (a b : R) :
    (skewCentroF k a b).det = (twoTridiagT k a b).det := by
  rw [det_skewCentroF_eq_det_blockA_sq_add_smul, blockA_sq_add_smul_one_eq_twoTridiagT hk]

/-- For $k = 1$, $\det(\mathcal{F}_2(a, b)) = b^2$. -/
theorem det_skewCentroF_one {R : Type*} [CommRing R] (a b : R) :
    (skewCentroF 1 a b).det = b ^ 2 := by
  rw [det_skewCentroF_eq_det_blockA_sq_add_smul, Matrix.det_fin_one, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_one, blockA_apply_self, mul_zero, zero_add,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- Counterexample showing that $\det(\mathcal{F}_{2k}(a, b)) = \det(\mathcal{T}_k(a, b))$ fails
at $k = 1$: at $(a, b) = (1, 1)$ over $\mathbb{Z}$, $\det(\mathcal{F}_2(1, 1)) = 1$ whereas
$\det(\mathcal{T}_1(1, 1)) = 0$. -/
theorem erratum_sec3_det_skewCentroF_one_ne_det_twoTridiagT :
    (skewCentroF 1 (1 : ℤ) 1).det = 1 ∧ (twoTridiagT 1 (1 : ℤ) 1).det = 0 ∧ (1 : ℤ) ≠ 0 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [det_skewCentroF_one]
    norm_num
  · rw [Matrix.det_fin_one, twoTridiagT_apply]
    norm_num

/-! ### Section 3: Parity Block-Diagonalization of $\mathcal{T}_k$ -/

/-- Canonical parity splitting equivalence `Fin (k / 2) ⊕ Fin ((k + 1) / 2) ≃ Fin k` sending
`Sum.inl i` to `2 * i + 1` and `Sum.inr i` to `2 * i`. -/
def paritySplitEquiv (k : ℕ) : Fin (k / 2) ⊕ Fin ((k + 1) / 2) ≃ Fin k where
  toFun
    | Sum.inl i => ⟨2 * (i : ℕ) + 1, by omega⟩
    | Sum.inr i => ⟨2 * (i : ℕ), by omega⟩
  invFun x :=
    if h : (x : ℕ) % 2 = 1 then Sum.inl ⟨(x : ℕ) / 2, by omega⟩
    else Sum.inr ⟨(x : ℕ) / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      have hmod : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
      simp only [hmod, ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff]
      omega
    | inr i =>
      have hmod : (2 * (i : ℕ)) % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      omega
  right_inv x := by
    dsimp only
    split_ifs with hmod
    · ext
      dsimp
      omega
    · ext
      dsimp
      omega

@[simp, grind =]
lemma paritySplitEquiv_inl_val (k : ℕ) (i : Fin (k / 2)) :
    (paritySplitEquiv k (Sum.inl i) : ℕ) = 2 * (i : ℕ) + 1 := by
  rfl

@[simp, grind =]
lemma paritySplitEquiv_inr_val (k : ℕ) (i : Fin ((k + 1) / 2)) :
    (paritySplitEquiv k (Sum.inr i) : ℕ) = 2 * (i : ℕ) := by
  rfl

/-- Parity permutation on `Fin k` placing the `k / 2` odd coordinates `2 * i + 1` before the
`(k + 1) / 2` even coordinates `2 * i`. -/
def parityPerm (k : ℕ) : Equiv.Perm (Fin k) :=
  ((finCongr (show k = k / 2 + (k + 1) / 2 by omega)).trans finSumFinEquiv.symm).trans
    (paritySplitEquiv k)

lemma parityPerm_apply_lt {k : ℕ} (x : Fin k) (hx : (x : ℕ) < k / 2) :
    (parityPerm k x : ℕ) = 2 * (x : ℕ) + 1 := by
  have hsum : finSumFinEquiv.symm (finCongr (show k = k / 2 + (k + 1) / 2 by omega) x) =
      Sum.inl ⟨(x : ℕ), hx⟩ :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
  rw [parityPerm, Equiv.trans_apply, Equiv.trans_apply, hsum, paritySplitEquiv_inl_val]

lemma parityPerm_apply_ge {k : ℕ} (x : Fin k) (hx : k / 2 ≤ (x : ℕ)) :
    (parityPerm k x : ℕ) = 2 * ((x : ℕ) - k / 2) := by
  have hsum : finSumFinEquiv.symm (finCongr (show k = k / 2 + (k + 1) / 2 by omega) x) =
      Sum.inr ⟨(x : ℕ) - k / 2, by omega⟩ :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp; omega)
  rw [parityPerm, Equiv.trans_apply, Equiv.trans_apply, hsum, paritySplitEquiv_inr_val]

/-- Permutation matrix $P$ associated with `parityPerm k`. -/
def parityPermMatrix (k : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin k) (Fin k) R :=
  (1 : Matrix (Fin k) (Fin k) R).submatrix id (parityPerm k)

lemma parityPermMatrix_def (k : ℕ) (R : Type*) [Zero R] [One R] :
    parityPermMatrix k R = (1 : Matrix (Fin k) (Fin k) R).submatrix id (parityPerm k) := by
  rfl

lemma parityPermMatrix_transpose_mul_mul {k : ℕ} {R : Type*} [Ring R]
    (M : Matrix (Fin k) (Fin k) R) :
    (parityPermMatrix k R)ᵀ * M * parityPermMatrix k R =
      M.submatrix (parityPerm k) (parityPerm k) := by
  ext i j
  simp [parityPermMatrix, Matrix.mul_apply, Matrix.one_apply]

private lemma twoTridiagT_apply_odd_odd {R : Type*} [Ring R] {k : ℕ} (a b : R)
    {u v : Fin k} {p q : ℕ} (hu : (u : ℕ) = 2 * p + 1) (hv : (v : ℕ) = 2 * q + 1) :
    twoTridiagT k a b u v =
      if p = q then if 2 * p + 2 = k then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
      else if q = p + 1 ∨ p = q + 1 then a ^ 2 else 0 := by
  rw [twoTridiagT_apply]
  have heq : (u = v) ↔ (p = q) := by
    rw [Fin.ext_iff, hu, hv]
    omega
  have h0 : (u : ℕ) ≠ 0 := by omega
  have hk : ((u : ℕ) + 1 = k) ↔ (2 * p + 2 = k) := by omega
  have hoff : ((v : ℕ) = (u : ℕ) + 2 ∨ (u : ℕ) = (v : ℕ) + 2) ↔ (q = p + 1 ∨ p = q + 1) := by
    omega
  simp [heq, h0, hk, hoff]

private lemma twoTridiagT_apply_even_even {R : Type*} [Ring R] {k : ℕ} (a b : R)
    {u v : Fin k} {p q : ℕ} (hu : (u : ℕ) = 2 * p) (hv : (v : ℕ) = 2 * q) :
    twoTridiagT k a b u v =
      if p = q then if p = 0 ∨ 2 * p + 1 = k then -a ^ 2 + b ^ 2 else -2 * a ^ 2 + b ^ 2
      else if q = p + 1 ∨ p = q + 1 then a ^ 2 else 0 := by
  rw [twoTridiagT_apply]
  have heq : (u = v) ↔ (p = q) := by
    rw [Fin.ext_iff, hu, hv]
    omega
  have h0 : ((u : ℕ) = 0 ∨ (u : ℕ) + 1 = k) ↔ (p = 0 ∨ 2 * p + 1 = k) := by omega
  have hoff : ((v : ℕ) = (u : ℕ) + 2 ∨ (u : ℕ) = (v : ℕ) + 2) ↔ (q = p + 1 ∨ p = q + 1) := by
    omega
  simp [heq, h0, hoff]

private lemma twoTridiagT_apply_odd_even {R : Type*} [Ring R] {k : ℕ} (a b : R)
    {u v : Fin k} {p q : ℕ} (hu : (u : ℕ) = 2 * p + 1) (hv : (v : ℕ) = 2 * q) :
    twoTridiagT k a b u v = 0 := by
  rw [twoTridiagT_apply]
  have hne : u ≠ v := fun h ↦ by
    have hval := congrArg Fin.val h
    omega
  have hoff : ¬ ((v : ℕ) = (u : ℕ) + 2 ∨ (u : ℕ) = (v : ℕ) + 2) := by omega
  simp [hne, hoff]

private lemma twoTridiagT_apply_even_odd {R : Type*} [Ring R] {k : ℕ} (a b : R)
    {u v : Fin k} {p q : ℕ} (hu : (u : ℕ) = 2 * p) (hv : (v : ℕ) = 2 * q + 1) :
    twoTridiagT k a b u v = 0 := by
  rw [twoTridiagT_apply]
  have hne : u ≠ v := fun h ↦ by
    have hval := congrArg Fin.val h
    omega
  have hoff : ¬ ((v : ℕ) = (u : ℕ) + 2 ∨ (u : ℕ) = (v : ℕ) + 2) := by omega
  simp [hne, hoff]

/-- Parity reindexing of $\mathcal{T}_{2m+1}$ gives the block-diagonal matrix
$\mathrm{diag}(H_m, K_{m+1})$. -/
theorem submatrix_paritySplitEquiv_odd {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (twoTridiagT (2 * m + 1) a b).submatrix
        (paritySplitEquiv (2 * m + 1)) (paritySplitEquiv (2 * m + 1)) =
      Matrix.fromBlocks
        ((tridiagH m a b).submatrix (finCongr (by omega)) (finCongr (by omega))) 0 0
        ((tridiagK (m + 1) a b).submatrix (finCongr (by omega)) (finCongr (by omega))) := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, tridiagH_apply, finCongr_apply]
    rw [twoTridiagT_apply_odd_odd a b (paritySplitEquiv_inl_val _ i)
      (paritySplitEquiv_inl_val _ j)]
    have hk : 2 * (i : ℕ) + 2 ≠ 2 * m + 1 := by omega
    simp [Fin.ext_iff, hk]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact twoTridiagT_apply_odd_even a b (paritySplitEquiv_inl_val _ i)
      (paritySplitEquiv_inr_val _ j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact twoTridiagT_apply_even_odd a b (paritySplitEquiv_inr_val _ i)
      (paritySplitEquiv_inl_val _ j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, tridiagK_apply, finCongr_apply]
    rw [twoTridiagT_apply_even_even a b (paritySplitEquiv_inr_val _ i)
      (paritySplitEquiv_inr_val _ j)]
    simp [Fin.ext_iff]

/-- Permutation conjugation $P^T \mathcal{T}_{2m+1} P$ equals `blockDiagFin H_m K_{m+1}` (up to
the canonical `finCongr` size cast). -/
theorem parityPermMatrix_mul_twoTridiagT_odd {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (parityPermMatrix (2 * m + 1) R)ᵀ * twoTridiagT (2 * m + 1) a b *
        parityPermMatrix (2 * m + 1) R =
      (Matrix.blockDiagFin (tridiagH m a b) (tridiagK (m + 1) a b)).submatrix
        (finCongr (show 2 * m + 1 = m + (m + 1) by omega))
        (finCongr (show 2 * m + 1 = m + (m + 1) by omega)) := by
  rw [parityPermMatrix_transpose_mul_mul]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, finCongr_apply, finCongr_apply]
  have hcast_lt (x : Fin (2 * m + 1)) (hx : (x : ℕ) < m) :
      Fin.cast (show 2 * m + 1 = m + (m + 1) by omega) x = Fin.castAdd (m + 1) ⟨x, hx⟩ :=
    Fin.ext rfl
  have hcast_ge (x : Fin (2 * m + 1)) (hx : m ≤ (x : ℕ)) :
      Fin.cast (show 2 * m + 1 = m + (m + 1) by omega) x =
        Fin.natAdd m ⟨(x : ℕ) - m, by omega⟩ :=
    Fin.ext (by simp; omega)
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
  · have hi' : (i : ℕ) < (2 * m + 1) / 2 := by omega
    have hj' : (j : ℕ) < (2 * m + 1) / 2 := by omega
    rw [twoTridiagT_apply_odd_odd a b (parityPerm_apply_lt i hi') (parityPerm_apply_lt j hj'),
      hcast_lt i hi, hcast_lt j hj, Matrix.blockDiagFin_castAdd_castAdd, tridiagH_apply]
    have hk : 2 * (i : ℕ) + 2 ≠ 2 * m + 1 := by omega
    simp [Fin.ext_iff, hk]
  · have hi' : (i : ℕ) < (2 * m + 1) / 2 := by omega
    have hj' : (2 * m + 1) / 2 ≤ (j : ℕ) := by omega
    rw [hcast_lt i hi, hcast_ge j (by omega), Matrix.blockDiagFin_castAdd_natAdd]
    exact twoTridiagT_apply_odd_even a b (parityPerm_apply_lt i hi') (parityPerm_apply_ge j hj')
  · have hi' : (2 * m + 1) / 2 ≤ (i : ℕ) := by omega
    have hj' : (j : ℕ) < (2 * m + 1) / 2 := by omega
    rw [hcast_ge i (by omega), hcast_lt j hj, Matrix.blockDiagFin_natAdd_castAdd]
    exact twoTridiagT_apply_even_odd a b (parityPerm_apply_ge i hi') (parityPerm_apply_lt j hj')
  · have hi' : (2 * m + 1) / 2 ≤ (i : ℕ) := by omega
    have hj' : (2 * m + 1) / 2 ≤ (j : ℕ) := by omega
    rw [twoTridiagT_apply_even_even a b (parityPerm_apply_ge i hi') (parityPerm_apply_ge j hj'),
      hcast_ge i (by omega), hcast_ge j (by omega), Matrix.blockDiagFin_natAdd_natAdd,
      tridiagK_apply]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [Fin.ext_iff, hdiv]

/-- Parity reindexing of $\mathcal{T}_{2m}$ gives the block-diagonal matrix
$\mathrm{diag}(N_m, Q_m)$. -/
theorem submatrix_paritySplitEquiv_even {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (twoTridiagT (2 * m) a b).submatrix (paritySplitEquiv (2 * m)) (paritySplitEquiv (2 * m)) =
      Matrix.fromBlocks
        ((tridiagN m a b).submatrix (finCongr (by omega)) (finCongr (by omega))) 0 0
        ((tridiagQ m a b).submatrix (finCongr (by omega)) (finCongr (by omega))) := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, tridiagN_apply, finCongr_apply]
    rw [twoTridiagT_apply_odd_odd a b (paritySplitEquiv_inl_val _ i)
      (paritySplitEquiv_inl_val _ j)]
    have hk : (2 * (i : ℕ) + 2 = 2 * m) ↔ ((i : ℕ) + 1 = m) := by omega
    simp [Fin.ext_iff, hk]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact twoTridiagT_apply_odd_even a b (paritySplitEquiv_inl_val _ i)
      (paritySplitEquiv_inr_val _ j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact twoTridiagT_apply_even_odd a b (paritySplitEquiv_inr_val _ i)
      (paritySplitEquiv_inl_val _ j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, tridiagQ_apply, finCongr_apply]
    rw [twoTridiagT_apply_even_even a b (paritySplitEquiv_inr_val _ i)
      (paritySplitEquiv_inr_val _ j)]
    have hk : 2 * (i : ℕ) + 1 ≠ 2 * m := by omega
    simp [Fin.ext_iff, hk]

/-- Permutation conjugation $P^T \mathcal{T}_{2m} P$ equals `blockDiagFin N_m Q_m` (up to the
canonical `finCongr` size cast). -/
theorem parityPermMatrix_mul_twoTridiagT_even {R : Type*} [Ring R] (m : ℕ) (a b : R) :
    (parityPermMatrix (2 * m) R)ᵀ * twoTridiagT (2 * m) a b * parityPermMatrix (2 * m) R =
      (Matrix.blockDiagFin (tridiagN m a b) (tridiagQ m a b)).submatrix
        (finCongr (show 2 * m = m + m by omega))
        (finCongr (show 2 * m = m + m by omega)) := by
  rw [parityPermMatrix_transpose_mul_mul]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, finCongr_apply, finCongr_apply]
  have hcast_lt (x : Fin (2 * m)) (hx : (x : ℕ) < m) :
      Fin.cast (show 2 * m = m + m by omega) x = Fin.castAdd m ⟨x, hx⟩ :=
    Fin.ext rfl
  have hcast_ge (x : Fin (2 * m)) (hx : m ≤ (x : ℕ)) :
      Fin.cast (show 2 * m = m + m by omega) x = Fin.natAdd m ⟨(x : ℕ) - m, by omega⟩ :=
    Fin.ext (by simp; omega)
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
  · have hi' : (i : ℕ) < (2 * m) / 2 := by omega
    have hj' : (j : ℕ) < (2 * m) / 2 := by omega
    rw [twoTridiagT_apply_odd_odd a b (parityPerm_apply_lt i hi') (parityPerm_apply_lt j hj'),
      hcast_lt i hi, hcast_lt j hj, Matrix.blockDiagFin_castAdd_castAdd, tridiagN_apply]
    have hk : (2 * (i : ℕ) + 2 = 2 * m) ↔ ((i : ℕ) + 1 = m) := by omega
    simp [Fin.ext_iff, hk]
  · have hi' : (i : ℕ) < (2 * m) / 2 := by omega
    have hj' : (2 * m) / 2 ≤ (j : ℕ) := by omega
    rw [hcast_lt i hi, hcast_ge j (by omega), Matrix.blockDiagFin_castAdd_natAdd]
    exact twoTridiagT_apply_odd_even a b (parityPerm_apply_lt i hi') (parityPerm_apply_ge j hj')
  · have hi' : (2 * m) / 2 ≤ (i : ℕ) := by omega
    have hj' : (j : ℕ) < (2 * m) / 2 := by omega
    rw [hcast_ge i (by omega), hcast_lt j hj, Matrix.blockDiagFin_natAdd_castAdd]
    exact twoTridiagT_apply_even_odd a b (parityPerm_apply_ge i hi') (parityPerm_apply_lt j hj')
  · have hi' : (2 * m) / 2 ≤ (i : ℕ) := by omega
    have hj' : (2 * m) / 2 ≤ (j : ℕ) := by omega
    rw [twoTridiagT_apply_even_even a b (parityPerm_apply_ge i hi') (parityPerm_apply_ge j hj'),
      hcast_ge i (by omega), hcast_ge j (by omega), Matrix.blockDiagFin_natAdd_natAdd,
      tridiagQ_apply]
    have hdiv : (2 * m) / 2 = m := by omega
    have hk : 2 * ((i : ℕ) - m) + 1 ≠ 2 * m := by omega
    simp [Fin.ext_iff, hdiv, hk]

/-- Determinant factorization $\det(\mathcal{T}_{2m+1}(a, b)) = \det(H_m(a, b))
\det(K_{m+1}(a, b))$. -/
theorem det_twoTridiagT_odd {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (twoTridiagT (2 * m + 1) a b).det = (tridiagH m a b).det * (tridiagK (m + 1) a b).det := by
  rw [← Matrix.det_submatrix_equiv_self (paritySplitEquiv (2 * m + 1)),
    submatrix_paritySplitEquiv_odd, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]

/-- Determinant factorization $\det(\mathcal{T}_{2m}(a, b)) = \det(N_m(a, b)) \det(Q_m(a, b))$. -/
theorem det_twoTridiagT_even {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (twoTridiagT (2 * m) a b).det = (tridiagN m a b).det * (tridiagQ m a b).det := by
  rw [← Matrix.det_submatrix_equiv_self (paritySplitEquiv (2 * m)),
    submatrix_paritySplitEquiv_even, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]

/-- Square determinant identity $\det(\mathcal{T}_{2m}(a, b)) = \det(Q_m(a, b))^2$. -/
theorem det_twoTridiagT_even_sq {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (twoTridiagT (2 * m) a b).det = (tridiagQ m a b).det ^ 2 := by
  rw [det_twoTridiagT_even, ← det_tridiagQ_eq_det_tridiagN, sq]

/-- For every $m \ge 1$,
$\det(\mathcal{F}_{4m+2}(a, b)) = \det(H_m(a, b)) \det(K_{m+1}(a, b))$. -/
theorem det_skewCentroF_odd_eq_mul_det {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (a b : R) :
    (skewCentroF (2 * m + 1) a b).det = (tridiagH m a b).det * (tridiagK (m + 1) a b).det := by
  rw [det_skewCentroF_eq_det_twoTridiagT (Or.inr (by omega)), det_twoTridiagT_odd]

/-- For every $m \in \mathbb{N}$,
$\det(\mathcal{F}_{4m}(a, b)) = \det(N_m(a, b)) \det(Q_m(a, b))$. -/
theorem det_skewCentroF_even_eq_mul_det {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (skewCentroF (2 * m) a b).det = (tridiagN m a b).det * (tridiagQ m a b).det := by
  rw [det_skewCentroF_eq_det_twoTridiagT (by omega), det_twoTridiagT_even]

/-- For every $m \in \mathbb{N}$, $\det(\mathcal{F}_{4m}(a, b)) = \det(Q_m(a, b))^2$. -/
theorem det_skewCentroF_even_eq_sq_det {R : Type*} [CommRing R] (m : ℕ) (a b : R) :
    (skewCentroF (2 * m) a b).det = (tridiagQ m a b).det ^ 2 := by
  rw [det_skewCentroF_even_eq_mul_det, ← det_tridiagQ_eq_det_tridiagN, sq]

/-- Counterexample showing that the printed formula $P^T \mathcal{F}_k P = \mathrm{diag}(N_{k/2},
Q_{k/2})$ fails for $k = 4$: no permutation $\sigma \in S_4$ can conjugate `skewCentroF 2 1 0` to
`Matrix.blockDiagFin (tridiagN 2 1 0) (tridiagQ 2 1 0)` over $\mathbb{Z}$, because the former has
zero diagonal whereas the latter has $(0, 0)$ entry $-2$. -/
theorem erratum_sec3_perm_matrix_F_ne_blockDiag :
    ∀ σ : Equiv.Perm (Fin 4),
      (skewCentroF 2 (1 : ℤ) 0).submatrix σ σ ≠
        Matrix.blockDiagFin (tridiagN 2 (1 : ℤ) 0) (tridiagQ 2 (1 : ℤ) 0) := by
  intro σ h
  have h00 := congrFun (congrFun h 0) 0
  have hlhs : (skewCentroF 2 (1 : ℤ) 0).submatrix σ σ 0 0 = 0 := by
    rw [Matrix.submatrix_apply, skewCentroF_apply_self]
  have hrhs : Matrix.blockDiagFin (tridiagN 2 (1 : ℤ) 0) (tridiagQ 2 (1 : ℤ) 0) 0 0 = -2 := by
    change Matrix.blockDiagFin (tridiagN 2 (1 : ℤ) 0) (tridiagQ 2 (1 : ℤ) 0)
      (Fin.castAdd 2 0) (Fin.castAdd 2 0) = -2
    rw [Matrix.blockDiagFin_castAdd_castAdd, tridiagN_apply]
    norm_num
  rw [hlhs, hrhs] at h00
  omega

/-! ### Section 3: Final $\det(\mathcal{F}_{2k})$ Formulas in Terms of $w_i$ -/

/-- Final Section 3 formula for odd $k = 2 m + 1$ with $m \ge 2$ ($k \ge 5$). -/
theorem det_skewCentroF_two_mul_add_one_eq_recW {R : Type*} [CommRing R] {m : ℕ}
    (hm : 2 ≤ m) (a b : R) :
    (skewCentroF (2 * m + 1) a b).det =
      recW a b (m : ℤ) *
        ((-a ^ 2 + b ^ 2) ^ 2 * recW a b ((m : ℤ) - 1) -
          2 * a ^ 4 * (-a ^ 2 + b ^ 2) * recW a b ((m : ℤ) - 2) +
          a ^ 8 * recW a b ((m : ℤ) - 3)) := by
  rw [det_skewCentroF_odd_eq_mul_det (by omega), det_tridiagH_eq_recW,
    det_tridiagK_eq_recW (by omega)]
  have h1 : (((m + 1 : ℕ) : ℤ) - 2) = (m : ℤ) - 1 := by omega
  have h2 : (((m + 1 : ℕ) : ℤ) - 3) = (m : ℤ) - 2 := by omega
  have h3 : (((m + 1 : ℕ) : ℤ) - 4) = (m : ℤ) - 3 := by omega
  rw [h1, h2, h3]

/-- Final Section 3 formula for every odd $k \ge 5$ in terms of `recW`. -/
theorem det_skewCentroF_of_odd_eq_recW {R : Type*} [CommRing R] {k : ℕ}
    (hk_odd : Odd k) (hk : 5 ≤ k) (a b : R) :
    (skewCentroF k a b).det =
      recW a b (((k : ℤ) - 1) / 2) *
        ((-a ^ 2 + b ^ 2) ^ 2 * recW a b (((k : ℤ) - 3) / 2) -
          2 * a ^ 4 * (-a ^ 2 + b ^ 2) * recW a b (((k : ℤ) - 5) / 2) +
          a ^ 8 * recW a b (((k : ℤ) - 7) / 2)) := by
  obtain ⟨m, rfl⟩ := hk_odd
  have h0 : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by omega
  have h1 : (((2 * m + 1 : ℕ) : ℤ) - 3) / 2 = (m : ℤ) - 1 := by omega
  have h2 : (((2 * m + 1 : ℕ) : ℤ) - 5) / 2 = (m : ℤ) - 2 := by omega
  have h3 : (((2 * m + 1 : ℕ) : ℤ) - 7) / 2 = (m : ℤ) - 3 := by omega
  rw [h0, h1, h2, h3]
  exact det_skewCentroF_two_mul_add_one_eq_recW (by omega) a b

/-- Exact Section 3 determinant formula for the boundary odd case $k = 3$:
$\det(\mathcal{F}_6(a, b)) = w_1(a, b) ((-a^2 + b^2)^2 - a^4)$. -/
theorem det_skewCentroF_three {R : Type*} [CommRing R] (a b : R) :
    (skewCentroF 3 a b).det = recW a b 1 * ((-a ^ 2 + b ^ 2) ^ 2 - a ^ 4) := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, det_skewCentroF_odd_eq_mul_det le_rfl,
    det_tridiagH_eq_recW, det_tridiagK_two]
  rfl

/-- Final Section 3 formula for even $k = 2 m$ with $m \ge 1$ ($k \ge 2$). -/
theorem det_skewCentroF_two_mul_eq_recW {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (a b : R) :
    (skewCentroF (2 * m) a b).det =
      ((-a ^ 2 + b ^ 2) * recW a b ((m : ℤ) - 1) - a ^ 4 * recW a b ((m : ℤ) - 2)) ^ 2 := by
  rw [det_skewCentroF_even_eq_sq_det, det_tridiagQ_eq_recW hm]

/-- Final Section 3 formula for every even $k \ge 2$ in terms of `recW`. -/
theorem det_skewCentroF_of_even_eq_recW {R : Type*} [CommRing R] {k : ℕ}
    (hk_even : Even k) (hk : 2 ≤ k) (a b : R) :
    (skewCentroF k a b).det =
      ((-a ^ 2 + b ^ 2) * recW a b (((k : ℤ) / 2) - 1) -
        a ^ 4 * recW a b (((k : ℤ) / 2) - 2)) ^ 2 := by
  obtain ⟨m, rfl⟩ := hk_even
  rw [← two_mul m]
  have hdiv : ((2 * m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  rw [hdiv]
  exact det_skewCentroF_two_mul_eq_recW (by omega) a b

/-- Counterexample showing that the printed odd-$k$ `recW` formula fails at $k = 3$: at
$(a, b) = (1, 1)$ over $\mathbb{Z}$, $\det(\mathcal{F}_6(1, 1)) = 1$, whereas the printed formula
evaluates to $0$. -/
theorem erratum_sec3_det_skewCentroF_three_ne_formula :
    (skewCentroF 3 (1 : ℤ) 1).det = 1 ∧
      recW (1 : ℤ) 1 (((3 : ℤ) - 1) / 2) *
        ((-1 ^ 2 + 1 ^ 2 : ℤ) ^ 2 * recW (1 : ℤ) 1 (((3 : ℤ) - 3) / 2) -
          2 * (1 : ℤ) ^ 4 * (-1 ^ 2 + 1 ^ 2 : ℤ) * recW (1 : ℤ) 1 (((3 : ℤ) - 5) / 2) +
          (1 : ℤ) ^ 8 * recW (1 : ℤ) 1 (((3 : ℤ) - 7) / 2)) = 0 ∧
      (1 : ℤ) ≠ 0 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [det_skewCentroF_three, recW_one]
    norm_num
  · have h1 : (((3 : ℤ) - 1) / 2) = 1 := by norm_num
    have h0 : (((3 : ℤ) - 3) / 2) = 0 := by norm_num
    have hm1 : (((3 : ℤ) - 5) / 2) = -1 := by norm_num
    have hm2 : (((3 : ℤ) - 7) / 2) = -2 := by norm_num
    rw [h1, h0, hm1, hm2, recW_one, recW_zero, recW_neg_one, recW_of_lt_zero _ _ (by omega)]
    norm_num

end Papers.arxiv_1606_03447
