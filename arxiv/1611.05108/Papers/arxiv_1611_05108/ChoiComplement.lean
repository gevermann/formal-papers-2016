/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin-Yau Tam, Pingping Zhang, "Weak log
   majorization and determinantal inequalities", arXiv:1611.05108 (v1),
   https://arxiv.org/abs/1611.05108. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1611_05108.WeakLogMajorization

import Mathlib.Tactic.NormNum

/-!
# Weak Majorization Complementary to Choi's Determinantal Inequality

This module formalizes Section 1 (Theorem 1.2, Eq. (1.6)) and Section 3 of
`arXiv:1611.05108v1` (*"Weak log majorization and determinantal inequalities"* by Tin-Yau Tam
and Pingping Zhang):

1. **Lemma 3.1 (`inv_submatrix_le_submatrix_inv`, `inv_diagBlock_le_diagBlock_inv`)**:
   for an invertible positive semidefinite matrix `A` and any principal submatrix `[A]`,
   `[A]⁻¹ ≤ [A⁻¹]`.
2. **Theorem 1.2 (Eq. (1.6), `choi_prod_det_sum_inv_diagBlock_le`)**:
   for positive definite `A_0, ..., A_{r-1} ∈ ℙ_n` (`0 < r`) partitioned along `(m, hn)`,
   `∏ j, det(∑ i, (A_i^{(j)})⁻¹) ≤ det(∑ i, A_i⁻¹)`.
3. **Theorem 3.2 (Eq. (3.1), `choi_weaklySubmajorizedBy`, `choi_rpow_weaklySubmajorizedBy`)**:
   for every `p ≥ 1`,
   `λ(⨁ j, ∑ i, (A_i^{(j)})⁻¹)^p ≺_w λ(∑ i, A_i⁻¹)^p`.
4. **Remark 3.3 (`choi_det_ineq_iff_forall_rpow_pos`)**:
   equivalence of Choi's determinantal inequality with its `p`-th power form for `p > 0`.
5. **Question 3.4 (Eq. (3.4), `ChoiWeakLogMajorizationQuestion`,
   `choi_weakLog_iff_forall_rpow_Ioo`, `choi_weakLog_fin_two`)**:
   the weak log-majorization open problem, its equivalence with `0 < p < 1` in Theorem 3.2,
   and its unconditional proof in the `n = 2, k = 2, m = ![1, 1]` case.

## Main declarations

* `Papers.arxiv_1611_05108.inv_submatrix_le_submatrix_inv`,
  `Papers.arxiv_1611_05108.inv_diagBlock_le_diagBlock_inv`
* `Papers.arxiv_1611_05108.choi_prod_det_sum_inv_diagBlock_le`
* `Papers.arxiv_1611_05108.choi_weaklySubmajorizedBy`,
  `Papers.arxiv_1611_05108.choi_rpow_weaklySubmajorizedBy`
* `Papers.arxiv_1611_05108.choi_det_ineq_iff_forall_rpow_pos`
* `Papers.arxiv_1611_05108.ChoiWeakLogMajorizationQuestion`,
  `Papers.arxiv_1611_05108.choi_weakLog_iff_forall_rpow_Ioo`,
  `Papers.arxiv_1611_05108.choi_weakLog_fin_two`

## Source correspondence

* `arXiv:1611.05108v1`, Section 1 (Theorem 1.2, Eq. (1.6)) and Section 3
  (Lemma 3.1, Theorem 3.2 / Eq. (3.1), Remark 3.3, Question 3.4 / Eq. (3.4)).
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_1611_05108

/-! ### 1. Principal Submatrix Inverse Bound and Choi's Inequality -/

section Lemma31AndChoi

/-- **Lemma 3.1 (`arXiv:1611.05108v1`)**:
For an invertible positive semidefinite matrix `A ∈ M_n(ℂ)` and any principal submatrix
`A.submatrix f f` (`f : Fin d ↪ Fin n`), `(A.submatrix f f)⁻¹ ≤ (A⁻¹).submatrix f f`. -/
theorem inv_submatrix_le_submatrix_inv {d n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hU : IsUnit A) (f : Fin d ↪ Fin n) :
    (A.submatrix f f)⁻¹ ≤ (A⁻¹).submatrix f f :=
  hA.inv_submatrix_le_submatrix_inv hU f

/-- Diagonal-block specialization of Lemma 3.1: for `A ∈ ℙ_n` partitioned along `(m, hn)`,
`(A_j)⁻¹ ≤ (A⁻¹)_j`. -/
theorem inv_diagBlock_le_diagBlock_inv {k n : ℕ} (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (j : Fin k) :
    (diagBlock A m hn j)⁻¹ ≤ diagBlock (A⁻¹) m hn j :=
  hA.inv_submatrix_le_submatrix_inv (blockEmb m hn j)

/-- **Theorem 1.2 (`arXiv:1611.05108v1`, Eq. (1.6))**:
Let `A_0, ..., A_{r-1} ∈ ℙ_n` (`0 < r`) with diagonal blocks `A_i^{(j)} = diagBlock (A i) m hn j`.
Then `∏ j, det(∑ i, (A_i^{(j)})⁻¹) ≤ det(∑ i, A_i⁻¹)`. -/
theorem choi_prod_det_sum_inv_diagBlock_le {r k n : ℕ} (hr : 0 < r)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef) :
    ∏ j : Fin k, (∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹).det ≤
      (∑ i : Fin r, (A i)⁻¹).det := by
  let e : (Σ j : Fin k, Fin (m j)) ≃ Fin n := blockEquiv m hn
  let Aσ : Fin r → Matrix (Σ j : Fin k, Fin (m j)) (Σ j : Fin k, Fin (m j)) ℂ :=
    fun i ↦ (A i).submatrix e e
  have hAσ : ∀ i : Fin r, (Aσ i).PosDef := fun i ↦ (hA i).submatrix e.injective
  have hchoi := Matrix.PosDef.prod_det_sum_inv_sigmaBlock_le_det_sum_inv hr Aσ hAσ
  have hlhs : ∀ j : Fin k,
      (∑ i : Fin r, (Matrix.sigmaBlock (Aσ i) j j)⁻¹).det =
        (∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹).det := fun j ↦ by
    congr 1
  have hrhs : (∑ i : Fin r, (Aσ i)⁻¹).det = (∑ i : Fin r, (A i)⁻¹).det := by
    have hsum_sub : (∑ i : Fin r, (Aσ i)⁻¹) =
        (∑ i : Fin r, (A i)⁻¹).submatrix e e := by
      ext p q
      simp only [Matrix.sum_apply, Aσ, submatrix_equiv_inv, Matrix.submatrix_apply]
    rw [hsum_sub, Matrix.det_submatrix_equiv_self e]
  simp_rw [hlhs] at hchoi
  rw [hrhs] at hchoi
  exact hchoi

end Lemma31AndChoi

/-! ### 2. Positivity Helpers and Theorem 3.2 -/

section Theorem32

/-- The block direct sum of sums of inverses of diagonal blocks of positive definite matrices is
positive definite. -/
theorem directSum_sum_inv_diagBlock_posDef {r k n : ℕ} (hr : 0 < r)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef) :
    (directSum m hn (fun j : Fin k ↦ ∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹)).PosDef :=
  (directSum_posDef_iff m hn _).mpr fun j ↦
    Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦
      (diagBlock_posDef (hA i) m hn j).inv

/-- **Theorem 3.2 (`p = 1` base case, `arXiv:1611.05108v1`, Section 3)**:
Under the hypotheses of Theorem 1.2,
`λ(⨁ j, ∑ i, (A_i^{(j)})⁻¹) ≺_w λ(∑ i, A_i⁻¹)`. -/
theorem choi_weaklySubmajorizedBy {r k n : ℕ} (hr : 0 < r)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef) :
    TauCeti.WeaklySubmajorizedBy
      (hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian)
      (hermEigFin
        (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          fun i _ ↦ (hA i).inv).isHermitian) := by
  let S : Matrix (Fin n) (Fin n) ℂ := ∑ i : Fin r, (A i)⁻¹
  have hS_pos : S.PosDef :=
    Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦ (hA i).inv
  let L : Matrix (Fin n) (Fin n) ℂ :=
    directSum m hn (fun j : Fin k ↦ ∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹)
  let M : Matrix (Fin n) (Fin n) ℂ :=
    directSum m hn (fun j : Fin k ↦ ∑ i : Fin r, diagBlock ((A i)⁻¹) m hn j)
  have hL_pos : L.PosDef := directSum_sum_inv_diagBlock_posDef hr m hn A hA
  have hM_eq_diag : M = diagBlocks S m hn := by
    dsimp only [M, S]
    rw [diagBlocks_def]
    refine congrArg (directSum m hn) (funext fun j ↦ ?_)
    ext a b
    simp [diagBlock_apply, Matrix.sum_apply]
  have hM_pos : M.PosDef := by
    rw [hM_eq_diag, diagBlocks_def]
    exact (directSum_posDef_iff m hn _).mpr fun j ↦ diagBlock_posDef hS_pos m hn j
  have hLM : L ≤ M := by
    refine directSum_le_directSum m hn fun j ↦ ?_
    rw [Matrix.le_iff, ← Finset.sum_sub_distrib, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hterm : ∀ i : Fin r,
        (diagBlock ((A i)⁻¹) m hn j - (diagBlock (A i) m hn j)⁻¹).PosSemidef := fun i ↦
      Matrix.le_iff.mp (inv_diagBlock_le_diagBlock_inv m hn (hA i) j)
    refine ⟨?_, fun x ↦ ?_⟩
    · ext a b
      simp only [conjTranspose_apply, Matrix.sum_apply]
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hterm i).isHermitian.apply a b
    · have hsum_mul : (∑ i : Fin r, (diagBlock ((A i)⁻¹) m hn j - (diagBlock (A i) m hn j)⁻¹)) *ᵥ
          x = ∑ i : Fin r, (diagBlock ((A i)⁻¹) m hn j - (diagBlock (A i) m hn j)⁻¹) *ᵥ x := by
        ext a
        simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hsum_mul, dotProduct_sum]
      exact Finset.sum_nonneg fun i _ ↦ (hterm i).dotProduct_mulVec_nonneg x
  have hLM_eig : hermEigFin hL_pos.isHermitian ≤ hermEigFin hM_pos.isHermitian :=
    hermEigFin_le_of_le hL_pos.isHermitian hM_pos.isHermitian hLM
  let e : (Σ j : Fin k, Fin (m j)) ≃ Fin n := blockEquiv m hn
  let Sσ : Matrix (Σ j : Fin k, Fin (m j)) (Σ j : Fin k, Fin (m j)) ℂ := S.submatrix e e
  have hSσ_herm : Sσ.IsHermitian := hS_pos.isHermitian.submatrix e
  have hcard : Fintype.card (Σ j : Fin k, Fin (m j)) = Fintype.card (Fin n) := by
    simp [Fintype.card_sigma, hn]
  have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hM_sub : M = (Matrix.diagSigmaBlock Sσ).submatrix e.symm e.symm := by
    rw [hM_eq_diag, diagBlocks_eq_submatrix_diagSigmaBlock]
  have hBD_herm : (Matrix.diagSigmaBlock Sσ).IsHermitian := hSσ_herm.diagSigmaBlock
  have hM_eig : hermEigFin hM_pos.isHermitian =
      hBD_herm.eigenvalues₀ ∘ finCongr (hcard.trans hcard_fin).symm := by
    have hM_sub_herm : ((Matrix.diagSigmaBlock Sσ).submatrix e.symm e.symm).IsHermitian :=
      hM_sub ▸ hM_pos.isHermitian
    have h1 : hermEigFin hM_pos.isHermitian = hermEigFin hM_sub_herm := by
      congr 1
    have h2 := eigenvalues₀_isHermitian_submatrix_equiv e.symm hcard hBD_herm
    ext l
    rw [h1, hermEigFin_def, Function.comp_apply]
    have h3 : hM_sub_herm.eigenvalues₀ (finCongr (Fintype.card_fin n).symm l) =
        (hBD_herm.submatrix e.symm).eigenvalues₀
          (finCongr (Fintype.card_fin n).symm l) := by
      congr 1
    rw [h3, h2, Function.comp_apply]
    congr 1
  have hS_eig : hermEigFin hS_pos.isHermitian =
      hSσ_herm.eigenvalues₀ ∘ finCongr (hcard.trans hcard_fin).symm := by
    have hS_sub : S = Sσ.submatrix e.symm e.symm := by ext p q; simp [Sσ, e]
    have hS_sub_herm : (Sσ.submatrix e.symm e.symm).IsHermitian := hS_sub ▸ hS_pos.isHermitian
    have h1 : hermEigFin hS_pos.isHermitian = hermEigFin hS_sub_herm := by congr 1
    have h2 := eigenvalues₀_isHermitian_submatrix_equiv e.symm hcard hSσ_herm
    ext l
    rw [h1, hermEigFin_def, Function.comp_apply]
    have h3 : hS_sub_herm.eigenvalues₀ (finCongr (Fintype.card_fin n).symm l) =
        (hSσ_herm.submatrix e.symm).eigenvalues₀ (finCongr (Fintype.card_fin n).symm l) := by
      congr 1
    rw [h3, h2, Function.comp_apply]
    congr 1
  have hkyfan : TauCeti.MajorizedBy hBD_herm.eigenvalues₀ hSσ_herm.eigenvalues₀ :=
    hSσ_herm.eigenvalues₀_diagSigmaBlock_majorizedBy
  have hkyfan_sub : TauCeti.WeaklySubmajorizedBy
      (hermEigFin hM_pos.isHermitian) (hermEigFin hS_pos.isHermitian) := by
    rw [hM_eig, hS_eig]
    exact weaklySubmajorizedBy_finCongr (hcard.trans hcard_fin)
      hBD_herm.eigenvalues₀_antitone hSσ_herm.eigenvalues₀_antitone hkyfan.weaklySubmajorizedBy
  exact (TauCeti.WeaklySubmajorizedBy.of_le hLM_eig).trans hkyfan_sub

/-- **Theorem 3.2 (`arXiv:1611.05108v1`, Eq. (3.1))**:
Under the conditions of Theorem 1.2, for every `p ≥ 1`,
`λ(⨁ j, ∑ i, (A_i^{(j)})⁻¹)^p ≺_w λ(∑ i, A_i⁻¹)^p`. -/
theorem choi_rpow_weaklySubmajorizedBy {r k n : ℕ} (hr : 0 < r)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef)
    {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.WeaklySubmajorizedBy
      (fun l : Fin n ↦
        hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian l ^ p)
      (fun l : Fin n ↦
        hermEigFin
          (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            fun i _ ↦ (hA i).inv).isHermitian l ^ p) := by
  have hbase := choi_weaklySubmajorizedBy hr m hn A hA
  have hL_nonneg : ∀ l : Fin n,
      0 ≤ hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian l := fun l ↦ by
    rw [hermEigFin_eq_eigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA)]
    exact (eigFin_pos (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isPosSpecDiag l).le
  have hR_nonneg : ∀ l : Fin n,
      0 ≤ hermEigFin
        (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          fun i _ ↦ (hA i).inv).isHermitian l := fun l ↦ by
    rw [hermEigFin_eq_eigFin
      (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦ (hA i).inv)]
    exact (eigFin_pos
      (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        fun i _ ↦ (hA i).inv).isPosSpecDiag l).le
  exact hbase.rpow_of_one_le hL_nonneg hR_nonneg hp

end Theorem32

/-! ### 3. Remark 3.3 and Weak Log-Majorization Open Question (Question 3.4) -/

section Remark33AndQuestion34

/-- **Remark 3.3 (`arXiv:1611.05108v1`)**:
Choi's determinantal inequality Eq. (1.6) is equivalent to its `p`-th power form for all
`p > 0`:
`det(⨁ j, ∑ i, (A_i^{(j)})⁻¹)^p ≤ det(∑ i, A_i⁻¹)^p`. -/
theorem choi_det_ineq_iff_forall_rpow_pos {r k n : ℕ} (hr : 0 < r)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef) :
    (∏ j : Fin k, (∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹).det ≤
        (∑ i : Fin r, (A i)⁻¹).det) ↔
      ∀ p : ℝ, 0 < p →
        ((directSum m hn (fun j : Fin k ↦ ∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹)).det.re) ^ p ≤
          ((∑ i : Fin r, (A i)⁻¹).det.re) ^ p := by
  let hL := directSum_sum_inv_diagBlock_posDef hr m hn A hA
  let hR : (∑ i : Fin r, (A i)⁻¹).PosDef :=
    Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦ (hA i).inv
  have hL_pos := Complex.pos_iff.mp hL.det_pos
  have hR_pos := Complex.pos_iff.mp hR.det_pos
  have hL_eq : (∏ j : Fin k, (∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹).det) =
      ((directSum m hn (fun j : Fin k ↦ ∑ i : Fin r, (diagBlock (A i) m hn j)⁻¹)).det.re : ℂ) := by
    rw [← det_directSum m hn]
    exact Complex.ext rfl hL_pos.2.symm
  have hR_eq : (∑ i : Fin r, (A i)⁻¹).det = (((∑ i : Fin r, (A i)⁻¹).det.re : ℝ) : ℂ) :=
    Complex.ext rfl hR_pos.2.symm
  rw [hL_eq, hR_eq, Complex.le_def]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  refine ⟨fun hle p hp ↦ Real.rpow_le_rpow hL_pos.1.le hle hp.le, fun hall ↦ ?_⟩
  have h1 := hall 1 zero_lt_one
  simpa only [Real.rpow_one] using h1

/-- **Question 3.4 (`arXiv:1611.05108v1`, Eq. (3.4))**:
Open weak log-majorization problem complementary to Choi's determinantal inequality:
for every `r ≥ 1`, block partition `(m, hn)`, and `A_0, ..., A_{r-1} ∈ ℙ_n`,
`λ(⨁ j, ∑ i, (A_i^{(j)})⁻¹) ≺_{w log} λ(∑ i, A_i⁻¹)`. -/
def ChoiWeakLogMajorizationQuestion : Prop :=
  ∀ {r k n : ℕ} (hr : 0 < r) (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef),
    Convex.WeaklyLogSubmajorizedBy
      (hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian)
      (hermEigFin
        (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          fun i _ ↦ (hA i).inv).isHermitian)

theorem choiWeakLogMajorizationQuestion_def :
    ChoiWeakLogMajorizationQuestion ↔
      ∀ {r k n : ℕ} (hr : 0 < r) (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
        (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef),
        Convex.WeaklyLogSubmajorizedBy
          (hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian)
          (hermEigFin
            (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
              fun i _ ↦ (hA i).inv).isHermitian) := Iff.rfl

/-- **Equivalence of Question 3.4 with `0 < p < 1` in Theorem 3.2 (`arXiv:1611.05108v1`,
Section 3)**:
For fixed `A_0, ..., A_{r-1} ∈ ℙ_n`, the weak log-majorization Eq. (3.4) holds if and only
if the `p`-th power weak majorization Eq. (3.1) holds for all `p ∈ (0, 1)`. -/
theorem choi_weakLog_iff_forall_rpow_Ioo {r k n : ℕ} (hr : 0 < r)
    (m : Fin k → ℕ) (hn : ∑ j : Fin k, m j = n)
    (A : Fin r → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i : Fin r, (A i).PosDef) :
    Convex.WeaklyLogSubmajorizedBy
        (hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian)
        (hermEigFin
          (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
            fun i _ ↦ (hA i).inv).isHermitian) ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        TauCeti.WeaklySubmajorizedBy
          (fun l : Fin n ↦
            hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian l ^ p)
          (fun l : Fin n ↦
            hermEigFin
              (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
                fun i _ ↦ (hA i).inv).isHermitian l ^ p) := by
  let hL := directSum_sum_inv_diagBlock_posDef hr m hn A hA
  let hR : (∑ i : Fin r, (A i)⁻¹).PosDef :=
    Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦ (hA i).inv
  have hL_pos : ∀ l : Fin n, 0 < hermEigFin hL.isHermitian l := fun l ↦ by
    rw [hermEigFin_eq_eigFin hL]; exact eigFin_pos hL.isPosSpecDiag l
  have hR_pos : ∀ l : Fin n, 0 < hermEigFin hR.isHermitian l := fun l ↦ by
    rw [hermEigFin_eq_eigFin hR]; exact eigFin_pos hR.isPosSpecDiag l
  refine ⟨fun hlog p hp ↦ (hlog.rpow_of_nonneg hp.1.le).weaklySubmajorizedBy, fun h01 ↦ ?_⟩
  exact Convex.WeaklyLogSubmajorizedBy.of_forall_Ioo_weaklySubmajorizedBy hL_pos hR_pos h01
    (fun p hp1 ↦ choi_rpow_weaklySubmajorizedBy hr m hn A hA hp1)

/-- **Two-dimensional `1 ⊕ 1` case of Question 3.4 (`arXiv:1611.05108v1`, Section 3)**:
When `n = 2`, `k = 2`, and `m = ![1, 1]`, the weak log-majorization Eq. (3.4) holds
unconditionally by combining Choi's determinantal inequality Eq. (1.6) and Theorem 3.2
Eq. (3.1) at `p = 1`. -/
theorem choi_weakLog_fin_two {r : ℕ} (hr : 0 < r)
    (A : Fin r → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ i : Fin r, (A i).PosDef) :
    let m : Fin 2 → ℕ := ![1, 1]
    have hn : ∑ j : Fin 2, m j = 2 := by simp [Fin.sum_univ_two, m]
    Convex.WeaklyLogSubmajorizedBy
      (hermEigFin (directSum_sum_inv_diagBlock_posDef hr m hn A hA).isHermitian)
      (hermEigFin
        (Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          fun i _ ↦ (hA i).inv).isHermitian) := by
  intro m hn
  let hL := directSum_sum_inv_diagBlock_posDef hr m hn A hA
  let hR : (∑ i : Fin r, (A i)⁻¹).PosDef :=
    Matrix.PosDef.finset_sum ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦ (hA i).inv
  have hL_pos : ∀ l : Fin 2, 0 < hermEigFin hL.isHermitian l := fun l ↦ by
    rw [hermEigFin_eq_eigFin hL]; exact eigFin_pos hL.isPosSpecDiag l
  have hR_pos : ∀ l : Fin 2, 0 < hermEigFin hR.isHermitian l := fun l ↦ by
    rw [hermEigFin_eq_eigFin hR]; exact eigFin_pos hR.isPosSpecDiag l
  rw [Convex.weaklyLogSubmajorizedBy_def]
  refine ⟨hL_pos, hR_pos, fun q ↦ ?_⟩
  rw [TauCeti.decSort_eq_self_of_antitone (hermEigFin_antitone hL.isHermitian),
    TauCeti.decSort_eq_self_of_antitone (hermEigFin_antitone hR.isHermitian)]
  rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq1
  · obtain rfl : q = 0 := by omega
    simp
  · have h1 : (Finset.univ.filter fun l : Fin 2 ↦ l.val < 1) = {0} := by
      ext l; fin_cases l <;> simp
    have hw := TauCeti.weaklySubmajorizedBy_def.mp (choi_weaklySubmajorizedBy hr m hn A hA) 1
    rw [TauCeti.decSort_eq_self_of_antitone (hermEigFin_antitone hL.isHermitian),
      TauCeti.decSort_eq_self_of_antitone (hermEigFin_antitone hR.isHermitian),
      TauCeti.prefixSum_def, TauCeti.prefixSum_def, h1, Finset.sum_singleton,
      Finset.sum_singleton] at hw
    rw [Convex.prefixProd_def, Convex.prefixProd_def, h1, Finset.prod_singleton,
      Finset.prod_singleton]
    exact hw
  · rw [Convex.prefixProd_of_le (by omega), Convex.prefixProd_of_le (by omega),
      Fin.prod_univ_two, Fin.prod_univ_two]
    have hchoi := choi_prod_det_sum_inv_diagBlock_le hr m hn A hA
    rw [← det_directSum m hn, det_eq_prod_hermEigFin hL.isHermitian, Fin.prod_univ_two] at hchoi
    have hR_det : (∑ i : Fin r, (A i)⁻¹).det =
        ((hermEigFin hR.isHermitian 0 * hermEigFin hR.isHermitian 1 : ℝ) : ℂ) := by
      rw [det_eq_prod_hermEigFin hR.isHermitian, Fin.prod_univ_two]
      push_cast
      rfl
    have hL_det : ((hermEigFin hL.isHermitian 0 : ℂ) * (hermEigFin hL.isHermitian 1 : ℂ)) =
        ((hermEigFin hL.isHermitian 0 * hermEigFin hL.isHermitian 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hL_det, hR_det, Complex.le_def] at hchoi
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true] at hchoi
    exact hchoi

end Remark33AndQuestion34

end Papers.arxiv_1611_05108
