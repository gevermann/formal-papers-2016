module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Complex
   Hadamard matrices attached to even orthogonal schemes of class 4", arXiv:1612.00926v1
   (2016-12-03), https://arxiv.org/abs/1612.00926. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1612_00926.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Refutations

Formalizes disproofs and concrete counterexamples on genuine carriers for the four compiled source
typographical discrepancies in `arXiv:1612.00926v1` (2016-12-03):

1. `20161203-arXiv.tex:102` (Equation (1), `P_{2,3}`): printed `-(q - 1)(q^{m - 1} - 1)` instead of
   `+(q - 1)(q^{m - 1} - 1)`, making row `2` of $P$ sum to `-2(q - 1)(q^{m - 1} - 1) < 0` (`≠ 0`).
2. `20161203-arXiv.tex:592` (`B_1[4, 2]`): printed `(q - 4) / 2` instead of `(q - 2) / 2`,
   contradicting `p_{1,4}^2 = p_{4,1}^2 = (q - 2) / 2` on every realizing scheme.
3. `appendix.tex:140` (`fa21`): printed `q^{2m} w_2^2 + 2(q^{2m} - 2) w_2 + 1` instead of
   `+ q^{2m}`, yielding `1 - q^{2m} ≠ 0` on every Case (i) root and a spurious degree-`6` factor.
4. `appendix.tex:181` (`sl(l)`): hardcoded `pijk(i, j, 1)` instead of `pijk(i, j, l)`, disagreeing
   with the true `l = 3` sum over $R_4(x)$ on `SympVertex (GaloisField 2 2) 2`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1612_00926

open AssociationScheme Matrix
open scoped BigOperators

/-! ### Erratum 1: Sign Error in $P_{2,3}$ (`20161203-arXiv.tex:102`) -/

section ErratumOne

/-- First eigenmatrix expression as printed at `20161203-arXiv.tex:99-106`, with the sign error
`P_{2,3} = -(q - 1)(q^{m - 1} - 1)` at line `102`. -/
noncomputable def sympTraceEigenmatrixPrinted (q m : ℕ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let qc : ℂ := q; let r : ℂ := qc ^ (m - 1); let qm : ℂ := qc ^ m
  Matrix.of ![
    ![1, (qc - 2) * qc ^ (2 * m - 1) / 2, qc ^ (2 * m) / 2, qc * (qc ^ (2 * m - 2) - 1), qc - 2],
    ![1, (qc - 2) * r / 2, qm / 2, -(qc - 1) * (r + 1), qc - 2],
    ![1, -(qc - 2) * r / 2, -qm / 2, -(qc - 1) * (r - 1), qc - 2],
    ![1, qm / 2, -qm / 2, 0, -1], ![1, -qm / 2, qm / 2, 0, -1]
  ]

/-- Definitional unfolding of `sympTraceEigenmatrixPrinted`. -/
theorem sympTraceEigenmatrixPrinted_def (q m : ℕ) :
    sympTraceEigenmatrixPrinted q m =
      let qc : ℂ := q; let r : ℂ := qc ^ (m - 1); let qm : ℂ := qc ^ m
      Matrix.of ![
        ![1, (qc - 2) * qc ^ (2 * m - 1) / 2, qc ^ (2 * m) / 2,
          qc * (qc ^ (2 * m - 2) - 1), qc - 2],
        ![1, (qc - 2) * r / 2, qm / 2, -(qc - 1) * (r + 1), qc - 2],
        ![1, -(qc - 2) * r / 2, -qm / 2, -(qc - 1) * (r - 1), qc - 2],
        ![1, qm / 2, -qm / 2, 0, -1], ![1, -qm / 2, qm / 2, 0, -1]
      ] := by rfl

/-- Entrywise evaluation of `sympTraceEigenmatrixPrinted`. -/
@[simp, grind =] theorem sympTraceEigenmatrixPrinted_apply (q m : ℕ) (k i : Fin 5) :
    sympTraceEigenmatrixPrinted q m k i =
      (let qc : ℂ := q; let r : ℂ := qc ^ (m - 1); let qm : ℂ := qc ^ m
      ![![1, (qc - 2) * qc ^ (2 * m - 1) / 2, qc ^ (2 * m) / 2,
          qc * (qc ^ (2 * m - 2) - 1), qc - 2],
        ![1, (qc - 2) * r / 2, qm / 2, -(qc - 1) * (r + 1), qc - 2],
        ![1, -(qc - 2) * r / 2, -qm / 2, -(qc - 1) * (r - 1), qc - 2],
        ![1, qm / 2, -qm / 2, 0, -1], ![1, -qm / 2, qm / 2, 0, -1]] k i) := by rfl

/-- Every nontrivial row `k ≠ j₀` of `firstEigenmatrix A E` sums to `0`. -/
theorem sum_firstEigenmatrix_eq_zero {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ} (hA : IsAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k : J} (hk : k ≠ j₀) :
    ∑ i : I, firstEigenmatrix A E k i = 0 := by
  have hsum_A : (∑ i : I, A i) * E k = (∑ i : I, firstEigenmatrix A E k i) • E k := by
    rw [Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ hE.adj_mul_idempotent i k
  have hzero : (∑ i : I, A i) * E k = 0 := by
    have hE0 : E j₀ * E k = 0 := hE.mul_eq_zero hk.symm
    have hall : ∑ i : I, A i = (Fintype.card X : ℂ) • E j₀ := by
      rw [hA.sum_eq_allOnes, hE.apply_j₀, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'),
        one_smul]
    rw [hall, Matrix.smul_mul, hE0, smul_zero]
  exact (smul_eq_zero.mp (hsum_A.symm.trans hzero)).resolve_right (hE.ne_zero k)

/-- With the printed sign error in `P_{2,3}`, row `2` sums to `-2(q - 1)(q^{m - 1} - 1)`. -/
theorem sum_row_two_sympTraceEigenmatrixPrinted {q m : ℕ} (hm : 2 ≤ m) :
    ∑ i : Fin 5, sympTraceEigenmatrixPrinted q m 2 i =
      -2 * ((q : ℂ) - 1) * ((q : ℂ) ^ (m - 1) - 1) := by
  have hqm : (q : ℂ) ^ m = (q : ℂ) * (q : ℂ) ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  simp only [Fin.sum_univ_five, sympTraceEigenmatrixPrinted_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hqm]
  ring

/-- Universal refutation of `20161203-arXiv.tex:102`: no association scheme can realize the
printed eigenmatrix `sympTraceEigenmatrixPrinted q m` for `q ≥ 4, m ≥ 2`. -/
theorem erratum_eigenmatrix_printed_impossible {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 5) A)
    (hE : hA.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    firstEigenmatrix A E ≠ sympTraceEigenmatrixPrinted q m := by
  intro hP
  have h0 : ∑ i : Fin 5, firstEigenmatrix A E 2 i = 0 :=
    sum_firstEigenmatrix_eq_zero hA hE (by decide)
  rw [hP, sum_row_two_sympTraceEigenmatrixPrinted hm] at h0
  have hre := congr_arg Complex.re h0
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hr4 : (4 : ℝ) ≤ (q : ℝ) ^ (m - 1) :=
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ (q : ℝ) ^ 1 := by linarith
      _ ≤ (q : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpow : (((q : ℂ) ^ (m - 1)).re) = (q : ℝ) ^ (m - 1) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.sub_im, Complex.natCast_im,
    Complex.one_im, Complex.neg_im, Complex.mul_im, Complex.zero_re, hpow] at hre
  nlinarith

/-- Concrete `(q, m) = (4, 2)` counterexample on `SympVertex (GaloisField 2 2) 2`: the actual
entry `P_{2,3}` equals `9`, whereas the printed matrix gives `-9`. -/
theorem erratum_eigenmatrix_printed_f4_two_witness (instF : Fintype (GaloisField 2 2))
    (instD : DecidableEq (GaloisField 2 2)) :
    let _ := instF; let _ := instD
    ∃ (h : IsSymmAssociationScheme (0 : Fin 5) (sympTraceAdj (GaloisField 2 2) 2))
      (E : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
        (SympVertex (GaloisField 2 2) 2) ℂ),
      h.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E ∧
        firstEigenmatrix (sympTraceAdj (GaloisField 2 2) 2) E 2 3 = 9 ∧
        sympTraceEigenmatrixPrinted 4 2 2 3 = -9 ∧
        firstEigenmatrix (sympTraceAdj (GaloisField 2 2) 2) E ≠
          sympTraceEigenmatrixPrinted 4 2 := by
  dsimp only
  obtain ⟨h, E, hE, hP⟩ := sympTraceAdj_f4_two_witness instF instD
  refine ⟨h, E, hE, ?_, ?_, erratum_eigenmatrix_printed_impossible h.isAssociationScheme hE
    (by decide) (by decide)⟩
  · rw [hP, sympTraceEigenmatrix_apply]; norm_num
  · rw [sympTraceEigenmatrixPrinted_apply]; norm_num

end ErratumOne

/-! ### Erratum 2: Typo in $B_1[4, 2]$ (`20161203-arXiv.tex:592`) -/

section ErratumTwo

/-- Universal refutation of `20161203-arXiv.tex:592`: on every 4-class symmetric association
scheme realizing `sympTraceEigenmatrix q m` (`4 ≤ q`, `2 ≤ m`), `p_{1,4}^2 = (q - 2) / 2` and
never the printed `(q - 4) / 2`. -/
theorem erratum_B1_42_ne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E) {q m : ℕ} (hq : 4 ≤ q)
    (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m) :
    (intersectionNumber A 1 4 2 : ℂ) = ((q : ℂ) - 2) / 2 ∧
      (intersectionNumber A 1 4 2 : ℂ) ≠ ((q : ℂ) - 4) / 2 := by
  have hval : (intersectionNumber A 1 4 2 : ℂ) = ((q : ℂ) - 2) / 2 := by
    rw [intersectionNumber_eq_sympTraceIntRational hS hE hq hm hP 1 4 2,
      sympTraceIntRational_def]
    simp
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have heq' : (q : ℂ) - 2 = (q : ℂ) - 4 := by linear_combination 2 * heq
  norm_num at heq'

/-- Concrete `(q, m) = (4, 2)` counterexample on `SympVertex (GaloisField 2 2) 2`:
`intersectionNumber (sympTraceAdj (GaloisField 2 2) 2) 1 4 2 = 1 ≠ 0`. -/
theorem erratum_B1_42_f4_two_witness (instF : Fintype (GaloisField 2 2))
    (instD : DecidableEq (GaloisField 2 2)) :
    let _ := instF; let _ := instD
    intersectionNumber (sympTraceAdj (GaloisField 2 2) 2) 1 4 2 = 1 ∧
      (intersectionNumber (sympTraceAdj (GaloisField 2 2) 2) 1 4 2 : ℂ) ≠
        ((4 : ℂ) - 4) / 2 := by
  dsimp only
  obtain ⟨h, E, hE, hP⟩ := sympTraceAdj_f4_two_witness instF instD
  have hne := erratum_B1_42_ne h hE (by decide) (by decide) hP
  have h1 : (intersectionNumber (sympTraceAdj (GaloisField 2 2) 2) 1 4 2 : ℂ) = 1 := by
    rw [hne.1]; norm_num
  exact ⟨Nat.cast_injective (R := ℂ) (by simpa using h1), hne.2⟩

end ErratumTwo

/-! ### Erratum 3: Constant-Term Typo in `fa21` (`appendix.tex:140`) -/

section ErratumThree

/-- The Magma polynomial `fa21 := a02D1 * w_2^2 - a02N1 * w_2 + 1` printed at
`appendix.tex:140` (with `+ 1` instead of `+ q^{2m}`). -/
noncomputable def magmaFa21Printed (q m : ℕ) (w₂ : ℂ) : ℂ :=
  (q : ℂ) ^ (2 * m) * w₂ ^ 2 + 2 * ((q : ℂ) ^ (2 * m) - 2) * w₂ + 1

/-- Definitional unfolding of `magmaFa21Printed`. -/
theorem magmaFa21Printed_def (q m : ℕ) (w₂ : ℂ) :
    magmaFa21Printed q m w₂ = (q : ℂ) ^ (2 * m) * w₂ ^ 2 + 2 * ((q : ℂ) ^ (2 * m) - 2) * w₂ + 1 :=
  by rfl

/-- The spurious degree-`6` elimination polynomial `5 q^{6m} - 90 q^{4m} + 313 q^{2m} - 128`
appearing at `appendix.tex:149-150` and `177` due to the `+ 1` typo in `fa21`. -/
noncomputable def magmaSpuriousDeg6 (q m : ℕ) : ℂ :=
  5 * (q : ℂ) ^ (6 * m) - 90 * (q : ℂ) ^ (4 * m) + 313 * (q : ℂ) ^ (2 * m) - 128

/-- Definitional unfolding of `magmaSpuriousDeg6`. -/
theorem magmaSpuriousDeg6_def (q m : ℕ) :
    magmaSpuriousDeg6 q m =
      5 * (q : ℂ) ^ (6 * m) - 90 * (q : ℂ) ^ (4 * m) + 313 * (q : ℂ) ^ (2 * m) - 128 := by rfl

/-- Universal refutation of `appendix.tex:140`: on every Case (i) root `w₂`, `magmaFa21Printed`
evaluates to `1 - q^{2m} ≠ 0`, and `magmaSpuriousDeg6 q m ≠ 0` for all `q ≥ 4, m ≥ 2`. -/
theorem erratum_appendix_fa21_ne_zero {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w₂ : ℂ}
    (hw₂ : w₂ ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w₂ + 1 = 0) :
    magmaFa21Printed q m w₂ = 1 - (q : ℂ) ^ (2 * m) ∧
      magmaFa21Printed q m w₂ ≠ 0 ∧ magmaSpuriousDeg6 q m ≠ 0 := by
  have hpow : (256 : ℝ) ≤ (q : ℝ) ^ (2 * m) := by
    have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
    calc (256 : ℝ) = 4 ^ 4 := by norm_num
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hq4 4
      _ ≤ (q : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
  have hq2m_ne : (q : ℂ) ^ (2 * m) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hcle : (q : ℂ) ^ (2 * m) * w₂ ^ 2 + 2 * ((q : ℂ) ^ (2 * m) - 2) * w₂ +
      (q : ℂ) ^ (2 * m) = 0 := by
    have h := congr_arg ((q : ℂ) ^ (2 * m) * ·) hw₂
    rw [mul_zero] at h
    convert h using 1
    field_simp [hq2m_ne]
  have hfa : magmaFa21Printed q m w₂ = 1 - (q : ℂ) ^ (2 * m) := by
    rw [magmaFa21Printed_def]; linear_combination hcle
  refine ⟨hfa, ?_, ?_⟩
  · rw [hfa]
    intro h0
    have hre := congr_arg Complex.re h0
    have hpow_re : (((q : ℂ) ^ (2 * m)).re) = (q : ℝ) ^ (2 * m) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, hpow_re] at hre
    linarith
  · intro h0
    let y : ℝ := (q : ℝ) ^ (2 * m)
    have hreal : magmaSpuriousDeg6 q m = ((5 * y ^ 3 - 90 * y ^ 2 + 313 * y - 128 : ℝ) : ℂ) := by
      have h4m : (q : ℂ) ^ (4 * m) = ((q : ℂ) ^ (2 * m)) ^ 2 := by
        rw [← pow_mul, show 2 * m * 2 = 4 * m by omega]
      have h6m : (q : ℂ) ^ (6 * m) = ((q : ℂ) ^ (2 * m)) ^ 3 := by
        rw [← pow_mul, show 2 * m * 3 = 6 * m by omega]
      have hy : (q : ℂ) ^ (2 * m) = (y : ℂ) := by
        dsimp [y]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
      rw [magmaSpuriousDeg6_def, h4m, h6m, hy]
      push_cast; rfl
    rw [hreal] at h0
    have hre : 5 * y ^ 3 - 90 * y ^ 2 + 313 * y - 128 = 0 := Complex.ofReal_eq_zero.mp h0
    have hy : 256 ≤ y := hpow
    nlinarith [sq_nonneg y]

/-- Concrete `(q, m) = (4, 2)` Case (i) witness for `appendix.tex:140`: `w₂ = -127/128 + i √255/128`
has unit modulus and satisfies Theorem 1(i), while `magmaFa21Printed 4 2 w₂ = -255 ≠ 0`. -/
theorem erratum_appendix_fa21_f4_two_witness :
    let w₂ : ℂ := (-127 / 128 : ℂ) + (Real.sqrt 255 / 128 : ℂ) * Complex.I
    ‖w₂‖ = 1 ∧
      w₂ ^ 2 + (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) * w₂ + 1 = 0 ∧
      magmaFa21Printed 4 2 w₂ = -255 ∧ magmaFa21Printed 4 2 w₂ ≠ 0 := by
  intro w₂
  have hsq : (Real.sqrt 255 : ℂ) ^ 2 = 255 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hroot : w₂ ^ 2 + (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) * w₂ + 1 = 0 := by
    dsimp [w₂]
    calc ((-127 / 128 : ℂ) + (Real.sqrt 255 / 128 : ℂ) * Complex.I) ^ 2 +
          (2 * ((4 : ℂ) ^ (2 * 2) - 2) / (4 : ℂ) ^ (2 * 2)) *
            ((-127 / 128 : ℂ) + (Real.sqrt 255 / 128 : ℂ) * Complex.I) + 1
        = ((127 ^ 2 - (Real.sqrt 255 : ℂ) ^ 2 - 2 * 127 * 127 + 128 ^ 2 : ℂ) +
            (2 * 127 * (Real.sqrt 255 : ℂ) - 2 * 127 * (Real.sqrt 255 : ℂ)) * Complex.I) /
            (128 ^ 2 : ℂ) := by
          ring_nf
          rw [Complex.I_sq]
          norm_num
      _ = 0 := by rw [hsq]; norm_num
  have hfa := erratum_appendix_fa21_ne_zero (by decide) (by decide) hroot
  have hnsq : Complex.normSq w₂ = 1 := by
    rw [Complex.normSq_apply]
    have him : w₂.im = Real.sqrt 255 / 128 := by simp [w₂]
    have hre : w₂.re = -127 / 128 := by simp [w₂]
    rw [hre, him]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 255 by norm_num)]
  have hnorm : ‖w₂‖ = 1 := by
    have hn : ‖w₂‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hnsq]
    nlinarith [norm_nonneg w₂]
  refine ⟨hnorm, hroot, ?_, hfa.2.1⟩
  rw [hfa.1]; norm_num

end ErratumThree

/-! ### Erratum 4: Index Typo `pijk(i, j, 1)` in `sl(l)` (`appendix.tex:181`) -/

section ErratumFour

/-- The Magma function `sl(l)` as printed at `appendix.tex:181` (evaluating `pijk(i, j, 1)` instead
of `pijk(i, j, l)`). -/
noncomputable def magmaSlPrinted (q m : ℕ) (w : Fin 5 → ℂ) : ℂ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
    sympTraceIntRational q m i j 1 * sympTraceIntRational q m 4 k i * (w i ^ 2 / (w j * w k))

/-- Definitional unfolding of `magmaSlPrinted`. -/
theorem magmaSlPrinted_def (q m : ℕ) (w : Fin 5 → ℂ) :
    magmaSlPrinted q m w =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        sympTraceIntRational q m i j 1 * sympTraceIntRational q m 4 k i *
          (w i ^ 2 / (w j * w k)) := by rfl

/-- The intended `l`-indexed sum `∑_{i,j,k} p_{i,j}^l p_{4,k}^i w_i^2 / (w_j w_k)` for
`appendix.tex:181`. -/
noncomputable def magmaSlTrue (q m : ℕ) (w : Fin 5 → ℂ) (l : Fin 5) : ℂ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
    sympTraceIntRational q m i j l * sympTraceIntRational q m 4 k i * (w i ^ 2 / (w j * w k))

/-- Definitional unfolding of `magmaSlTrue`. -/
theorem magmaSlTrue_def (q m : ℕ) (w : Fin 5 → ℂ) (l : Fin 5) :
    magmaSlTrue q m w l =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        sympTraceIntRational q m i j l * sympTraceIntRational q m 4 k i *
          (w i ^ 2 / (w j * w k)) := by rfl

/-- Concrete `(q, m) = (4, 2)` counterexample to `appendix.tex:181`: for the unimodular weight
vector `w = ![1, 1, 1, -1, 1]` on `SympVertex (GaloisField 2 2) 2`, the true `l = 3` sum evaluates
to `102` whereas `magmaSlPrinted` evaluates to `150`. -/
theorem erratum_appendix_sl_f4_two_witness :
    let w : Fin 5 → ℂ := ![1, 1, 1, -1, 1]
    (∀ i, ‖w i‖ = 1) ∧
      magmaSlPrinted 4 2 w = 150 ∧
      magmaSlTrue 4 2 w 3 = 102 ∧
      magmaSlPrinted 4 2 w ≠ magmaSlTrue 4 2 w 3 := by
  intro w
  have hnorm : ∀ i, ‖w i‖ = 1 := fun i ↦ by fin_cases i <;> simp [w]
  have hp : magmaSlPrinted 4 2 w = 150 := by
    rw [magmaSlPrinted_def]
    simp only [Fin.sum_univ_five, Fin.isValue, sympTraceIntRational_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, w]
    norm_num
  have ht : magmaSlTrue 4 2 w 3 = 102 := by
    rw [magmaSlTrue_def]
    simp only [Fin.sum_univ_five, Fin.isValue, sympTraceIntRational_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, w]
    norm_num
  exact ⟨hnorm, hp, ht, by rw [hp, ht]; norm_num⟩

end ErratumFour

end Papers.arxiv_1612_00926
