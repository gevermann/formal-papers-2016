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

public import PaperLib.Combinatorics.HadamardMatrix.TypeII
public import Papers.arxiv_1612_00926.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ideal Elimination and Classification of Complex Hadamard Matrices (`arXiv:1612.00926v1`)

Formalizes the pairwise-ratio reconstruction and Bose--Mesner Type-II lemmas (Lemmas 1 and 2),
the ideal elimination lemmas (Lemmas 3, 4, and 5), and the main classification theorem
(Theorem 1) for complex Hadamard matrices in the Bose--Mesner algebra of a $4$-class symmetric
association scheme with first eigenmatrix `sympTraceEigenmatrix q m` ($q \ge 4$, $m \ge 2$). All
proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1612_00926

open AssociationScheme Matrix
open scoped BigOperators

private lemma fin5_cases' (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

/-! ### Section 1: Pairwise-Ratio Reconstruction (Lemma 1) -/

section LemmaOne

/-- Lemma 1: rational reconstruction equivalence `(i) ↔ (ii)` for pairwise
ratio sums satisfying the 3- and 4-point determinant polynomial relations. -/
theorem lemma1_ratio_reconstruction {d : ℕ} {a : Fin (d + 1) → Fin (d + 1) → ℂ}
    (ha_symm : ∀ i j, i ≠ j → a i j = a j i)
    (hg : ∀ i j k, i < j → j < k → triRatioPoly (a i j) (a j k) (a i k) = 0)
    (hh : ∀ i j k l, i < j → j < k → k < l →
      quadRatioPoly (a i j) (a i k) (a i l) (a j k) (a j l) (a k l) = 0)
    {i₀ i₁ : Fin (d + 1)} (hi₀₁ : i₀ < i₁) (ha_ne : a i₀ i₁ ≠ 2 ∧ a i₀ i₁ ≠ -2)
    {w : Fin (d + 1) → ℂ} (hw₀ : w i₀ ≠ 0) (hw₁ : w i₁ ≠ 0)
    (ha₀₁ : w i₀ / w i₁ + w i₁ / w i₀ = a i₀ i₁) :
    (∀ i j, i ≠ j → w i ≠ 0 ∧ w j / w i + w i / w j = a i j) ↔
      ∀ i, i ≠ i₀ → i ≠ i₁ → a i₁ i * w i₁ - a i₀ i * w i₀ ≠ 0 ∧
        w i = (w i₁ ^ 2 - w i₀ ^ 2) / (a i₁ i * w i₁ - a i₀ i * w i₀) :=
  Matrix.pairRatioSum_iff_ratioFormula_of_lt ha_symm (fun hij hjk ↦ hg _ _ _ hij hjk)
    (fun hij hjk hkl ↦ hh _ _ _ _ hij hjk hkl) hi₀₁ ha_ne hw₀ hw₁ ha₀₁

/-- Lemma 1 (moreover): if all upper-triangular `a i j` are real and some
`-2 < (a i₀ i₁).re < 2`, then all entries of `w` have equal modulus. -/
theorem lemma1_norm_eq {d : ℕ} {a : Fin (d + 1) → Fin (d + 1) → ℂ}
    (ha_symm : ∀ i j, i ≠ j → a i j = a j i) {w : Fin (d + 1) → ℂ}
    {i₀ i₁ : Fin (d + 1)} (hi₀₁ : i₀ < i₁)
    (hw : ∀ i j, i ≠ j → w i ≠ 0 ∧ w j / w i + w i / w j = a i j)
    (him : ∀ i j, i < j → (a i j).im = 0)
    (hre : -2 < (a i₀ i₁).re ∧ (a i₀ i₁).re < 2) :
    ∀ i j, ‖w i‖ = ‖w j‖ := by
  refine Matrix.norm_eq_of_pairRatioSum hi₀₁.ne hw (fun i j hij ↦ ?_) hre
  rcases lt_or_gt_of_ne hij with h | h
  · exact him i j h
  · rw [ha_symm i j hij]; exact him j i h

end LemmaOne

/-! ### Section 2: Bose--Mesner Type-II and Hadamard Criteria (Lemma 2) -/

section LemmaTwo

open IsSymmAssociationScheme.IsPrimitiveIdempotentBasis
  (exists_smul_isHadamard_of_typeII_sum_adj typeII_sum_adj_iff)

/-- Lemma 2: a Bose--Mesner linear combination `schemeMatrix w A` is Type-II
iff `a` is a common zero of the Type-II polynomials `typeIIPoly P |X| k` for all `k ≠ j₀`. -/
theorem lemma2_typeII_boseMesner {d : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {i₀ j₀ : Fin (d + 1)} {A E : Fin (d + 1) → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme i₀ A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {w : Fin (d + 1) → ℂ} (hw : ∀ i, w i ≠ 0)
    {a : Fin (d + 1) → Fin (d + 1) → ℂ} (ha : ∀ i j, i ≠ j → pairRatioSum w i j = a i j) :
    (schemeMatrix w A).IsTypeII ↔
      ∀ k ≠ j₀, typeIIPoly (firstEigenmatrix A E) (Fintype.card X) k a = 0 := by
  rw [schemeMatrix_def, typeII_sum_adj_iff hS hE hw]
  refine forall₂_congr fun k _ ↦ ?_
  rw [typeIIPoly_apply]
  have hsum : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j,
      firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * a i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ha i j (Finset.mem_filter.mp hj).2.ne]
  rw [hsum]

/-- Lemma 2 (moreover): if one of the two equivalent Type-II conditions holds,
`a i j` are all real for `i < j`, and `-2 < (a i₀' i₁').re < 2` for some `i₀' < i₁'`, then
`schemeMatrix w A` is a nonzero scalar multiple of a complex Hadamard matrix. -/
theorem lemma2_isHadamard_smul {d : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {i₀ j₀ : Fin (d + 1)} {A E : Fin (d + 1) → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme i₀ A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {w : Fin (d + 1) → ℂ} (hw : ∀ i, w i ≠ 0)
    {a : Fin (d + 1) → Fin (d + 1) → ℂ} (ha : ∀ i j, i ≠ j → pairRatioSum w i j = a i j)
    (hcond : (schemeMatrix w A).IsTypeII ∨
      ∀ k ≠ j₀, typeIIPoly (firstEigenmatrix A E) (Fintype.card X) k a = 0)
    (him : ∀ i j, i < j → (a i j).im = 0)
    (hre : ∃ i₀' i₁' : Fin (d + 1), i₀' < i₁' ∧ -2 < (a i₀' i₁').re ∧ (a i₀' i₁').re < 2) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • schemeMatrix w A).IsHadamard := by
  have hpoly : ∀ k ≠ j₀, typeIIPoly (firstEigenmatrix A E) (Fintype.card X) k a = 0 :=
    hcond.elim (lemma2_typeII_boseMesner hS hE hw ha).mp id
  have hsum : ∀ k ≠ j₀,
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
        (∑ i : Fin (d + 1), firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) = 0 := by
    intro k hk
    have hk' := hpoly k hk
    rw [typeIIPoly_apply] at hk'
    have hsum' : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1) with i < j,
          firstEigenmatrix A E k i * firstEigenmatrix A E k j * a i j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ha i j (Finset.mem_filter.mp hj).2.ne]
    rwa [hsum']
  have him' : ∀ i j, i ≠ j → (pairRatioSum w i j).im = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [ha i j hij]; exact him i j h
    · rw [pairRatioSum_comm, ha j i hij.symm]; exact him j i h
  obtain ⟨i₀', i₁', hi', hre'⟩ := hre
  rw [schemeMatrix_def]
  exact exists_smul_isHadamard_of_typeII_sum_adj
    hS hE hw hsum him' ⟨i₀', i₁', hi'.ne, by rwa [ha i₀' i₁' hi'.ne]⟩

end LemmaTwo

/-! ### Section 3: Lemma 3 -/

section LemmaThree

private lemma sum_lt_fin_five_mv (f : Fin 5 → Fin 5 → MvPolynomial PairIdx5 ℂ) :
    (∑ i : Fin 5, ∑ j : Fin 5 with i < j, f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 4 := by
  simp [Fin.sum_univ_five, Finset.sum_filter]
  ring

private lemma sum_lt_fin_five (f : Fin 5 → Fin 5 → ℂ) :
    (∑ i : Fin 5, ∑ j : Fin 5 with i < j, f i j) =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 1 2 + f 1 3 + f 1 4 + f 2 3 + f 2 4 + f 3 4 := by
  simp [Fin.sum_univ_five, Finset.sum_filter]
  ring

/-- Polynomial identity in `MvPolynomial PairIdx5 ℂ` expressing $q^{2m} X_{1,2} + 2(q^{2m} - 2)$
as `-2 * (e₃ + e₄) - 4 * (X₀₄ - 2)`. -/
theorem symVar_a12_poly_eq (q m : ℕ) :
    MvPolynomial.C ((q : ℂ) ^ (2 * m)) * symVar 1 2 +
        MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - 2)) =
      -2 * (typeIIMvPoly q m 3 + typeIIMvPoly q m 4) - 4 * (symVar 0 4 - MvPolynomial.C 2) := by
  have hq2m : (q : ℂ) ^ (2 * m) = ((q : ℂ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2]
  rw [typeIIMvPoly_def, typeIIMvPoly_def, sum_lt_fin_five_mv, sum_lt_fin_five_mv]
  simp only [Fin.sum_univ_five, sympTraceEigenmatrix_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [symVar_of_lt (by decide : (0 : Fin 5) < 1), symVar_of_lt (by decide : (0 : Fin 5) < 2),
    symVar_of_lt (by decide : (0 : Fin 5) < 4), symVar_of_lt (by decide : (1 : Fin 5) < 2),
    symVar_of_lt (by decide : (1 : Fin 5) < 4), symVar_of_lt (by decide : (2 : Fin 5) < 4)]
  rw [hq2m]
  simp only [neg_div, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_zero, map_one,
    zero_mul, mul_zero, add_zero]
  rw [show MvPolynomial.C (q : ℂ) ^ m = 2 * MvPolynomial.C ((q : ℂ) ^ m / 2) by
    rw [← map_pow, show (2 : MvPolynomial PairIdx5 ℂ) = MvPolynomial.C 2 from rfl, ← map_mul]
    congr 1; ring]
  ring

/-- The polynomial $q^{2m} X_{1,2} + 2(q^{2m} - 2)$ lies in `schemeIdealOne q m`. -/
theorem symVar_a12_poly_mem_schemeIdealOne (q m : ℕ) :
    MvPolynomial.C ((q : ℂ) ^ (2 * m)) * symVar 1 2 +
        MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - 2)) ∈ schemeIdealOne q m := by
  rw [symVar_a12_poly_eq]
  have h3 : typeIIMvPoly q m 3 ∈ schemeIdealOne q m :=
    schemeIdeal_le_schemeIdealOne q m (typeIIMvPoly_mem_schemeIdeal q m (by decide))
  have h4 : typeIIMvPoly q m 4 ∈ schemeIdealOne q m :=
    schemeIdeal_le_schemeIdealOne q m (typeIIMvPoly_mem_schemeIdeal q m (by decide))
  have h04 : symVar 0 4 - MvPolynomial.C 2 ∈ schemeIdealOne q m :=
    symVar_04_sub_mem_schemeIdealOne q m
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ (-2) (Ideal.add_mem _ h3 h4))
    (Ideal.mul_mem_left _ 4 h04)

/-- For $q \ge 4$, $X_{1,2} - a_{1,2} \in \mathcal{I}_1$ (`schemeIdealOne q m`). -/
theorem symVar_a12_mem_schemeIdealOne {q m : ℕ} (hq : 4 ≤ q) :
    symVar 1 2 - MvPolynomial.C (paramA12 q m) ∈ schemeIdealOne q m := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqp : (q : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hq0
  have hmul : MvPolynomial.C (((q : ℂ) ^ (2 * m))⁻¹) *
      (MvPolynomial.C ((q : ℂ) ^ (2 * m)) * symVar 1 2 +
        MvPolynomial.C (2 * ((q : ℂ) ^ (2 * m) - 2))) =
      symVar 1 2 - MvPolynomial.C (paramA12 q m) := by
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hqp, map_one, one_mul,
      paramA12_def, sub_eq_add_neg (symVar 1 2), ← map_neg]
    congr 2
    field_simp [hqp]
  rw [← hmul]
  exact Ideal.mul_mem_left _ _ (symVar_a12_poly_mem_schemeIdealOne q m)

/-- Lemma 3: every common zero of `schemeIdealOne q m` ($q \ge 4$) satisfies
`symLookup x 1 2 = paramA12 q m`. -/
theorem lemma3_a12 {q m : ℕ} (hq : 4 ≤ q) {x : PairIdx5 → ℂ}
    (hx : ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval x f = 0) :
    symLookup x 1 2 = paramA12 q m := by
  have h := hx _ (symVar_a12_mem_schemeIdealOne hq)
  simpa [sub_eq_zero] using h

/-- Corollary of Lemma 3 for pairwise ratio sums of `w : Fin 5 → ℂ`. -/
theorem lemma3_a12_pairRatioSum {q m : ℕ} (hq : 4 ≤ q) {w : Fin 5 → ℂ} (hw : ∀ i, w i ≠ 0)
    (hx : ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval (pairRatioTuple w) f = 0) :
    pairRatioSum w 1 2 = paramA12 q m := by
  rw [← symLookup_pairRatioTuple hw]; exact lemma3_a12 hq hx

end LemmaThree

/-! ### Section 4: Scheme Type-II Polynomial Expansions and Lemma 4 -/

section LemmaFour

private lemma qpow_m_split {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ m = (q : ℂ) * (q : ℂ) ^ (m - 1) := by
  rw [← pow_succ', show m - 1 + 1 = m by omega]

private lemma schemeTypeIIPoly_expand {q m : ℕ} (hm : 2 ≤ m) (k : Fin 5)
    (a : Fin 5 → Fin 5 → ℂ) :
    schemeTypeIIPoly q m k a =
      let P := sympTraceEigenmatrix q m
      P k 0 * P k 1 * a 0 1 + P k 0 * P k 2 * a 0 2 + P k 0 * P k 3 * a 0 3 +
        P k 0 * P k 4 * a 0 4 + P k 1 * P k 2 * a 1 2 + P k 1 * P k 3 * a 1 3 +
        P k 1 * P k 4 * a 1 4 + P k 2 * P k 3 * a 2 3 + P k 2 * P k 4 * a 2 4 +
        P k 3 * P k 4 * a 3 4 +
        (P k 0 ^ 2 + P k 1 ^ 2 + P k 2 ^ 2 + P k 3 ^ 2 + P k 4 ^ 2 -
          ((q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) - 1)) := by
  have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  rw [schemeTypeIIPoly_apply, typeIIPoly_apply, sum_lt_fin_five, Fin.sum_univ_five, h2m]
  ring

private lemma schemeTypeIIPoly_one_eq {q m : ℕ} (hm : 2 ≤ m) (a : Fin 5 → Fin 5 → ℂ) :
    let qc : ℂ := q
    let r : ℂ := qc ^ (m - 1)
    let s : ℂ := qc ^ (2 * m - 2)
    schemeTypeIIPoly q m 1 a =
      1 * ((qc - 2) * r / 2) * a 0 1 + 1 * (qc * r / 2) * a 0 2 +
        1 * (-(qc - 1) * (r + 1)) * a 0 3 + 1 * (qc - 2) * a 0 4 +
        ((qc - 2) * r / 2) * (qc * r / 2) * a 1 2 +
        ((qc - 2) * r / 2) * (-(qc - 1) * (r + 1)) * a 1 3 +
        ((qc - 2) * r / 2) * (qc - 2) * a 1 4 +
        (qc * r / 2) * (-(qc - 1) * (r + 1)) * a 2 3 +
        (qc * r / 2) * (qc - 2) * a 2 4 +
        (-(qc - 1) * (r + 1)) * (qc - 2) * a 3 4 +
        (1 + ((qc - 2) * r / 2) ^ 2 + (qc * r / 2) ^ 2 +
          (-(qc - 1) * (r + 1)) ^ 2 + (qc - 2) ^ 2 - (qc ^ 2 * s - 1)) := by
  rw [schemeTypeIIPoly_expand hm]
  simp only [sympTraceEigenmatrix_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, qpow_m_split hm]
  ring

private lemma schemeTypeIIPoly_two_eq {q m : ℕ} (hm : 2 ≤ m) (a : Fin 5 → Fin 5 → ℂ) :
    let qc : ℂ := q
    let r : ℂ := qc ^ (m - 1)
    let s : ℂ := qc ^ (2 * m - 2)
    schemeTypeIIPoly q m 2 a =
      1 * (-(qc - 2) * r / 2) * a 0 1 + 1 * (-qc * r / 2) * a 0 2 +
        1 * ((qc - 1) * (r - 1)) * a 0 3 + 1 * (qc - 2) * a 0 4 +
        (-(qc - 2) * r / 2) * (-qc * r / 2) * a 1 2 +
        (-(qc - 2) * r / 2) * ((qc - 1) * (r - 1)) * a 1 3 +
        (-(qc - 2) * r / 2) * (qc - 2) * a 1 4 +
        (-qc * r / 2) * ((qc - 1) * (r - 1)) * a 2 3 +
        (-qc * r / 2) * (qc - 2) * a 2 4 +
        ((qc - 1) * (r - 1)) * (qc - 2) * a 3 4 +
        (1 + (-(qc - 2) * r / 2) ^ 2 + (-qc * r / 2) ^ 2 +
          ((qc - 1) * (r - 1)) ^ 2 + (qc - 2) ^ 2 - (qc ^ 2 * s - 1)) := by
  rw [schemeTypeIIPoly_expand hm]
  simp only [sympTraceEigenmatrix_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, qpow_m_split hm]
  ring

private lemma comb12_eq {q m : ℕ} (hm : 2 ≤ m) {a : Fin 5 → Fin 5 → ℂ}
    (ha04 : a 0 4 = 2) (ha14 : a 1 4 = a 0 1) (ha24 : a 2 4 = a 0 2) (ha34 : a 3 4 = a 0 3) :
    let qc : ℂ := q
    let r : ℂ := qc ^ (m - 1)
    let s : ℂ := qc ^ (2 * m - 2)
    (r - 1) * schemeTypeIIPoly q m 1 a - (r + 1) * schemeTypeIIPoly q m 2 a =
      (qc - 1) * (qc - 2) * s * a 0 1 + qc * (qc - 1) * s * a 0 2 -
        qc * (qc - 2) * s / 2 * a 1 2 - 2 * (qc - 1) ^ 2 * (s - 1) * a 0 3 +
        ((3 * qc ^ 2 - 2 * qc) * s - 4 * (qc - 1) ^ 2 - 2) := by
  have hrs : (q : ℂ) ^ (2 * m - 2) = ((q : ℂ) ^ (m - 1)) ^ 2 := by
    rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
  dsimp only
  rw [schemeTypeIIPoly_one_eq hm a, schemeTypeIIPoly_two_eq hm a, ha04, ha14, ha24, ha34, hrs]
  ring

private lemma diff12_eq {q m : ℕ} (hm : 2 ≤ m) {a : Fin 5 → Fin 5 → ℂ}
    (ha14 : a 1 4 = a 0 1) (ha24 : a 2 4 = a 0 2) (ha34 : a 3 4 = a 0 3) :
    let qc : ℂ := q
    let r : ℂ := qc ^ (m - 1)
    schemeTypeIIPoly q m 1 a - schemeTypeIIPoly q m 2 a =
      r * (qc - 1) * ((qc - 2) * a 0 1 + qc * a 0 2 - 2 * (qc - 1) * a 0 3 -
        (qc - 2) * a 1 3 - qc * a 2 3 + 4 * (qc - 1)) := by
  dsimp only
  rw [schemeTypeIIPoly_one_eq hm a, schemeTypeIIPoly_two_eq hm a, ha14, ha24, ha34]
  ring

/-- Helper: every common zero of `schemeIdealTwo q m` ($q \ge 4$, $m \ge 2$) satisfies
`symLookup x 0 3 = 2`. -/
theorem lemma4_a03 {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {x : PairIdx5 → ℂ}
    (hx : ∀ f ∈ schemeIdealTwo q m, MvPolynomial.eval x f = 0) :
    symLookup x 0 3 = 2 := by
  obtain ⟨hx1, ha01⟩ := eval_mem_schemeIdealTwo_iff.mp hx
  obtain ⟨hx0, ha04⟩ := eval_mem_schemeIdealOne_iff.mp hx1
  obtain ⟨hg, _, he⟩ := eval_mem_schemeIdeal_iff.mp hx0
  have ha12 : symLookup x 1 2 = paramA12 q m := lemma3_a12 hq hx1
  have ha14 : symLookup x 1 4 = 2 := by
    have h := hg 0 1 4 (by decide) (by decide)
    rw [triRatioPoly_apply, ha01, ha04] at h
    have hsq : (symLookup x 1 4 - 2) ^ 2 = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have ha02 : symLookup x 0 2 = symLookup x 1 2 := by
    have h := hg 0 1 2 (by decide) (by decide)
    rw [triRatioPoly_apply, ha01] at h
    have hsq : (symLookup x 0 2 - symLookup x 1 2) ^ 2 = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have ha24 : symLookup x 2 4 = symLookup x 1 2 := by
    have h := hg 0 2 4 (by decide) (by decide)
    rw [triRatioPoly_apply, ha04, ha02] at h
    have hsq : (symLookup x 2 4 - symLookup x 1 2) ^ 2 = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have ha34 : symLookup x 3 4 = symLookup x 0 3 := by
    have h := hg 0 3 4 (by decide) (by decide)
    rw [triRatioPoly_apply, ha04] at h
    have hsq : (symLookup x 3 4 - symLookup x 0 3) ^ 2 = 0 := by linear_combination h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have hs16 : (16 : ℝ) ≤ (q : ℝ) ^ (2 * m - 2) := pow_two_mul_sub_two_ge hq hm
  have hq4r : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (q : ℂ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ hq0
  have hq1_ne : (q : ℂ) - 1 ≠ 0 := by
    rw [show (q : ℂ) - 1 = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hs1_ne : (q : ℂ) ^ (2 * m - 2) - 1 ≠ 0 := by
    rw [show (q : ℂ) ^ (2 * m - 2) - 1 = (((q : ℝ) ^ (2 * m - 2) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hcomb : ((q : ℂ) ^ (m - 1) - 1) * schemeTypeIIPoly q m 1 (symLookup x) -
      ((q : ℂ) ^ (m - 1) + 1) * schemeTypeIIPoly q m 2 (symLookup x) = 0 := by
    rw [he 1 (by decide), he 2 (by decide), mul_zero, mul_zero, sub_zero]
  have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  rw [comb12_eq hm ha04 (by rw [ha14, ha01]) (by rw [ha24, ha02]) ha34,
    ha01, ha02, ha12, paramA12_def, h2m] at hcomb
  have hq2s : (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hq0) hs_ne
  have hcomb2 : ((q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2)) *
      ((q - 1) * (q - 2) * q ^ (2 * m - 2) * 2 +
        q * (q - 1) * q ^ (2 * m - 2) *
          (-(2 * (q ^ 2 * q ^ (2 * m - 2) - 2)) / (q ^ 2 * q ^ (2 * m - 2))) -
        q * (q - 2) * q ^ (2 * m - 2) / 2 *
          (-(2 * (q ^ 2 * q ^ (2 * m - 2) - 2)) / (q ^ 2 * q ^ (2 * m - 2))) -
        2 * (q - 1) ^ 2 * (q ^ (2 * m - 2) - 1) * symLookup x 0 3 +
        ((3 * q ^ 2 - 2 * q) * q ^ (2 * m - 2) - 4 * (q - 1) ^ 2 - 2)) = 0 := by
    rw [hcomb, mul_zero]
  field_simp [hq2s] at hcomb2
  have hfac : -2 * (symLookup x 0 3 - 2) * ((q : ℂ) - 1) ^ 2 * ((q : ℂ) ^ (2 * m - 2) - 1) =
      0 := by
    apply mul_left_cancel₀ hq2s
    rw [mul_zero]
    linear_combination hcomb2
  have hprod_ne : (-2 : ℂ) * ((q : ℂ) - 1) ^ 2 * ((q : ℂ) ^ (2 * m - 2) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq1_ne)) hs1_ne
  have h03 : symLookup x 0 3 - 2 = 0 := by
    by_contra hne
    exact hprod_ne (mul_left_cancel₀ hne (by linear_combination hfac))
  exact sub_eq_zero.mp h03

/-- Lemma 4: under the standing hypotheses ($q \ge 4$, $m \ge 2$,
$w_0 = w_4 = 1$, nowhere-zero $w$, and common zero of `schemeIdealOne q m`) and
`pairRatioSum w 0 1 = 2`, `(w 1, w 2, w 3)` is given by Theorem 1(i). -/
theorem lemma4_caseOne {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw₀ : w 0 = 1) (hw₄ : w 4 = 1) (hw_ne : ∀ i, w i ≠ 0)
    (hx : ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval (pairRatioTuple w) f = 0)
    (ha₀₁ : pairRatioSum w 0 1 = 2) :
    w 1 = 1 ∧
      w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0 ∧
      w 3 = 1 := by
  have hx0 : ∀ f ∈ schemeIdeal q m, MvPolynomial.eval (pairRatioTuple w) f = 0 :=
    (eval_mem_schemeIdealOne_iff.mp hx).1
  have ha₀₄ : symLookup (pairRatioTuple w) 0 4 = 2 := by
    rw [symLookup_pairRatioTuple hw_ne, pairRatioSum_apply, hw₀, hw₄]; norm_num
  have hx1 : ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval (pairRatioTuple w) f = 0 :=
    eval_mem_schemeIdealOne_iff.mpr ⟨hx0, ha₀₄⟩
  have hx2 : ∀ f ∈ schemeIdealTwo q m, MvPolynomial.eval (pairRatioTuple w) f = 0 :=
    eval_mem_schemeIdealTwo_iff.mpr ⟨hx1, by rwa [symLookup_pairRatioTuple hw_ne]⟩
  have hw₁ : w 1 = 1 := by
    rw [pairRatioSum_apply, hw₀, one_div, div_one] at ha₀₁
    have h1 := congr_arg (· * w 1) ha₀₁
    field_simp [hw_ne 1] at h1
    have hsq : (w 1 - 1) ^ 2 = 0 := by linear_combination h1
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have ha₀₃ : symLookup (pairRatioTuple w) 0 3 = 2 := lemma4_a03 hq hm hx2
  have hw₃ : w 3 = 1 := by
    rw [symLookup_pairRatioTuple hw_ne, pairRatioSum_apply, hw₀, one_div, div_one] at ha₀₃
    have h3 := congr_arg (· * w 3) ha₀₃
    field_simp [hw_ne 3] at h3
    have hsq : (w 3 - 1) ^ 2 = 0 := by linear_combination h3
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have ha₁₂ : pairRatioSum w 1 2 = paramA12 q m := lemma3_a12_pairRatioSum hq hw_ne hx1
  have hw₂ : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0 := by
    rw [pairRatioSum_apply, hw₁, one_div, div_one, paramA12_def] at ha₁₂
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqp : (q : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hw_ne 2, hqp] at ha₁₂ ⊢
    linear_combination ha₁₂
  exact ⟨hw₁, hw₂, hw₃⟩

end LemmaFour

/-! ### Section 5: Lemma 5 -/

section LemmaFive

private lemma paramA02_im_eq_zero {q m : ℕ} : (paramA02 q m).im = 0 := by
  have hreal : paramA02 q m =
      ((-(2 * ((q : ℝ) ^ (2 * m) - (q : ℝ) ^ 2 + 2 * (q : ℝ) - 2)) /
        ((q : ℝ) * ((q : ℝ) ^ (2 * m - 1) + (q : ℝ) - 2)) : ℝ) : ℂ) := by
    rw [paramA02_def]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [hreal, Complex.ofReal_im]

private lemma W_pos_real {qr sr : ℝ} (hq : 4 ≤ qr) (hs : 16 ≤ sr) :
    0 < 3 * qr ^ 2 * sr ^ 2 - qr ^ 2 * sr - 6 * qr * sr + 4 := by
  have h1 : 0 ≤ qr * (3 * sr - 1) - 6 := by nlinarith
  have h2 : 0 ≤ qr * sr := by nlinarith
  nlinarith

private lemma f3_pos_real {qr sr : ℝ} (hq : 4 ≤ qr) (hs : 16 ≤ sr) :
    0 < (qr + 1) * (2 * qr - 1) * qr ^ 4 * sr ^ 5 +
      (2 * qr + 1) * (qr ^ 2 - 7 * qr + 4) * qr ^ 3 * sr ^ 4 +
      (5 * qr ^ 3 + 27 * qr ^ 2 - 22 * qr - 4) * qr ^ 2 * sr ^ 3 -
      (qr ^ 3 + 11 * qr ^ 2 + 46 * qr - 56) * qr ^ 2 * sr ^ 2 +
      8 * (qr + 6) * (qr - 1) * qr * sr - 16 * qr + 16 := by
  let t : ℝ := qr - 4
  have ht : 0 ≤ t := by linarith
  have hqr : qr = t + 4 := by dsimp [t]; ring
  have hb1_16 : 0 < (qr + 1) * (2 * qr - 1) * qr * 16 +
      (2 * qr + 1) * (qr ^ 2 - 7 * qr + 4) := by
    rw [hqr]; nlinarith [sq_nonneg t]
  have hb1_mul : 0 < (qr + 1) * (2 * qr - 1) * qr := by rw [hqr]; nlinarith [sq_nonneg t]
  have hb1 : 0 < (qr + 1) * (2 * qr - 1) * qr * sr +
      (2 * qr + 1) * (qr ^ 2 - 7 * qr + 4) := by nlinarith
  have hb2_16 : 0 < (5 * qr ^ 3 + 27 * qr ^ 2 - 22 * qr - 4) * 16 -
      (qr ^ 3 + 11 * qr ^ 2 + 46 * qr - 56) := by
    rw [hqr]; nlinarith [sq_nonneg t]
  have hb2_mul : 0 < 5 * qr ^ 3 + 27 * qr ^ 2 - 22 * qr - 4 := by
    rw [hqr]; nlinarith [sq_nonneg t]
  have hb2 : 0 < (5 * qr ^ 3 + 27 * qr ^ 2 - 22 * qr - 4) * sr -
      (qr ^ 3 + 11 * qr ^ 2 + 46 * qr - 56) := by nlinarith
  have hb3_16 : 0 < 8 * (qr + 6) * (qr - 1) * qr * 16 - 16 * qr + 16 := by
    rw [hqr]; nlinarith [sq_nonneg t]
  have hb3_mul : 0 < 8 * (qr + 6) * (qr - 1) * qr := by rw [hqr]; nlinarith [sq_nonneg t]
  have hb3 : 0 < 8 * (qr + 6) * (qr - 1) * qr * sr - 16 * qr + 16 := by nlinarith
  have hqpos : 0 < qr := by linarith
  have hspos : 0 < sr := by linarith
  have hsum : (qr + 1) * (2 * qr - 1) * qr ^ 4 * sr ^ 5 +
      (2 * qr + 1) * (qr ^ 2 - 7 * qr + 4) * qr ^ 3 * sr ^ 4 +
      (5 * qr ^ 3 + 27 * qr ^ 2 - 22 * qr - 4) * qr ^ 2 * sr ^ 3 -
      (qr ^ 3 + 11 * qr ^ 2 + 46 * qr - 56) * qr ^ 2 * sr ^ 2 +
      8 * (qr + 6) * (qr - 1) * qr * sr - 16 * qr + 16 =
      qr ^ 3 * sr ^ 4 * ((qr + 1) * (2 * qr - 1) * qr * sr +
        (2 * qr + 1) * (qr ^ 2 - 7 * qr + 4)) +
      qr ^ 2 * sr ^ 2 * ((5 * qr ^ 3 + 27 * qr ^ 2 - 22 * qr - 4) * sr -
        (qr ^ 3 + 11 * qr ^ 2 + 46 * qr - 56)) +
      (8 * (qr + 6) * (qr - 1) * qr * sr - 16 * qr + 16) := by ring
  rw [hsum]
  have h1 : 0 < qr ^ 3 * sr ^ 4 := mul_pos (pow_pos hqpos 3) (pow_pos hspos 4)
  have h2 : 0 < qr ^ 2 * sr ^ 2 := mul_pos (pow_pos hqpos 2) (pow_pos hspos 2)
  linarith [mul_pos h1 hb1, mul_pos h2 hb2]

private def l5N01 (qc s : ℂ) : ℂ := 2 * (qc ^ 2 * s ^ 2 - (qc + 2) * (qc * s) + 2)
private def l5N02 (qc s : ℂ) : ℂ := -(2 * (qc ^ 2 * s - qc ^ 2 + 2 * qc - 2))
private def l5N12 (qc s : ℂ) : ℂ := -(2 * (qc ^ 2 * s - 2))
private def l5U (qc s L : ℂ) : ℂ := qc * s * L
private def l5V (qc s : ℂ) : ℂ := (qc - 1) * (s - 1)
private def l5W (qc s : ℂ) : ℂ := 3 * qc ^ 2 * s ^ 2 - qc ^ 2 * s - 6 * qc * s + 4

private def l5N03 (qc s : ℂ) : ℂ :=
  2 * (qc ^ 4 * s ^ 3 - qc ^ 4 * s - qc ^ 3 * s ^ 3 + 2 * qc ^ 3 * s ^ 2 + 3 * qc ^ 3 * s +
    2 * qc ^ 2 * s ^ 2 - 6 * qc ^ 2 * s - 4 * qc * s + 4)

private def l5H0c (qc s : ℂ) : ℂ :=
  2 * (3 * qc ^ 5 * s ^ 5 + qc ^ 5 * s ^ 4 + 5 * qc ^ 5 * s ^ 3 - qc ^ 5 * s ^ 2 -
    3 * qc ^ 4 * s ^ 5 - 9 * qc ^ 4 * s ^ 4 + 3 * qc ^ 4 * s ^ 3 - 7 * qc ^ 4 * s ^ 2 +
    12 * qc ^ 3 * s ^ 4 - 2 * qc ^ 3 * s ^ 3 - 16 * qc ^ 3 * s ^ 2 + 6 * qc ^ 3 * s -
    18 * qc ^ 2 * s ^ 3 + 20 * qc ^ 2 * s ^ 2 + 14 * qc ^ 2 * s + 16 * qc * s ^ 2 -
    16 * qc * s - 8 * qc - 8 * s + 8)

private def l5f3 (qc s : ℂ) : ℂ :=
  (qc + 1) * (2 * qc - 1) * qc ^ 4 * s ^ 5 +
    (2 * qc + 1) * (qc ^ 2 - 7 * qc + 4) * qc ^ 3 * s ^ 4 +
    (5 * qc ^ 3 + 27 * qc ^ 2 - 22 * qc - 4) * qc ^ 2 * s ^ 3 -
    (qc ^ 3 + 11 * qc ^ 2 + 46 * qc - 56) * qc ^ 2 * s ^ 2 +
    8 * (qc + 6) * (qc - 1) * qc * s - 16 * qc + 16

private lemma qpow_two_m_eq {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
  rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]

private lemma qpow_two_m_sub_one_eq {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * (q : ℂ) ^ (2 * m - 2) := by
  rw [← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]

private lemma qpow_four_m_sub_two_eq {q m : ℕ} (hm : 2 ≤ m) :
    (q : ℂ) ^ (4 * m - 2) = (q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * m - 2)) ^ 2 := by
  rw [← pow_mul, ← pow_add, show 2 + (2 * m - 2) * 2 = 4 * m - 2 by omega]

private lemma l5_denom_ne_zero {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) :
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    (q : ℂ) ≠ 0 ∧ s ≠ 0 ∧ (q : ℂ) ^ (m - 1) ≠ 0 ∧ (q : ℂ) - 1 ≠ 0 ∧ s - 1 ≠ 0 ∧
      (q : ℂ) * s - 1 ≠ 0 ∧ (q : ℂ) ^ 2 * s - 1 ≠ 0 ∧ (q : ℂ) * s + (q : ℂ) - 2 ≠ 0 := by
  have hqr : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsr : (16 : ℝ) ≤ (q : ℝ) ^ (2 * m - 2) := pow_two_mul_sub_two_ge hq hm
  have h2m2 : (q : ℂ) ^ (2 * m - 2) = (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) := by push_cast; rfl
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hq0, pow_ne_zero _ hq0, pow_ne_zero _ hq0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (q : ℂ) - 1 = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · rw [h2m2, show (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) - 1 =
      (((q : ℝ) ^ (2 * m - 2) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · rw [h2m2, show (q : ℂ) * (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) - 1 =
      (((q : ℝ) * (q : ℝ) ^ (2 * m - 2) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  · rw [h2m2, show (q : ℂ) ^ 2 * (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) - 1 =
      (((q : ℝ) ^ 2 * (q : ℝ) ^ (2 * m - 2) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  · rw [h2m2, show (q : ℂ) * (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) + (q : ℂ) - 2 =
      (((q : ℝ) * (q : ℝ) ^ (2 * m - 2) + (q : ℝ) - 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith)

private lemma l5_g012_alg {qc s L a₀₂ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hL_ne : L ≠ 0)
    (hL : L = qc * s + qc - 2)
    (h012 : triRatioPoly (l5N01 qc s / l5U qc s L) (l5N12 qc s / (qc ^ 2 * s)) a₀₂ = 0) :
    (qc * L * a₀₂ - l5N02 qc s) *
      (qc ^ 2 * s * l5U qc s L * a₀₂ - (l5N01 qc s * l5N12 qc s - l5N02 qc s * qc ^ 2 * s ^ 2)) =
      0 := by
  rw [triRatioPoly_apply] at h012
  dsimp only [l5U] at h012 ⊢
  field_simp at h012
  dsimp only [l5N01, l5N02, l5N12] at h012 ⊢
  rw [hL] at h012 ⊢
  linear_combination h012

private lemma l5_a03_oth_alg {qc s L a₀₂ a₀₃ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hq1 : qc - 1 ≠ 0)
    (hs1 : s - 1 ≠ 0) (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2)
    (ha02 : a₀₂ = (l5N01 qc s * l5N12 qc s - l5N02 qc s * qc ^ 2 * s ^ 2) /
      (qc ^ 2 * s * l5U qc s L))
    (hcomb : (qc - 1) * (qc - 2) * s * (l5N01 qc s / l5U qc s L) + qc * (qc - 1) * s * a₀₂ -
      qc * (qc - 2) * s / 2 * (l5N12 qc s / (qc ^ 2 * s)) - 2 * (qc - 1) ^ 2 * (s - 1) * a₀₃ +
      ((3 * qc ^ 2 - 2 * qc) * s - 4 * (qc - 1) ^ 2 - 2) = 0) :
    a₀₃ = l5N03 qc s / (qc * l5U qc s L * l5V qc s) := by
  rw [ha02] at hcomb
  dsimp only [l5U, l5V] at hcomb ⊢
  have hden : qc * (qc * s * L) * ((qc - 1) * (s - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq (mul_ne_zero (mul_ne_zero hq hs) hL_ne)) (mul_ne_zero hq1 hs1)
  field_simp at hcomb
  apply eq_div_of_mul_eq hden
  rw [mul_comm]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) hq1)
  dsimp only [l5N01, l5N02, l5N12, l5N03] at hcomb ⊢
  rw [hL] at hcomb ⊢
  linear_combination hcomb

private lemma l5_a13_oth_alg {qc s L a₁₃ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hq1 : qc - 1 ≠ 0)
    (hs1 : s - 1 ≠ 0) (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2) (hqs1 : qc * s - 1 ≠ 0)
    (hq2s1 : qc ^ 2 * s - 1 ≠ 0) (hW : l5W qc s ≠ 0)
    (hq0123 : let a₀₁ := l5N01 qc s / l5U qc s L
      let a₀₂ := (l5N01 qc s * l5N12 qc s - l5N02 qc s * qc ^ 2 * s ^ 2) /
        (qc ^ 2 * s * l5U qc s L)
      let a₀₃ := l5N03 qc s / (qc * l5U qc s L * l5V qc s)
      let a₁₂ := l5N12 qc s / (qc ^ 2 * s)
      let a₂₃ := ((qc - 2) * a₀₁ + qc * a₀₂ - 2 * (qc - 1) * a₀₃ - (qc - 2) * a₁₃ +
        4 * (qc - 1)) / qc
      quadRatioPoly a₀₁ a₀₂ a₀₃ a₁₂ a₁₃ a₂₃ = 0) :
    a₁₃ = l5H0c qc s / (l5U qc s L * l5V qc s * l5W qc s) := by
  dsimp only at hq0123
  let a₀₁ := l5N01 qc s / l5U qc s L
  let a₀₂ := (l5N01 qc s * l5N12 qc s - l5N02 qc s * qc ^ 2 * s ^ 2) / (qc ^ 2 * s * l5U qc s L)
  let a₀₃ := l5N03 qc s / (qc * l5U qc s L * l5V qc s)
  let a₁₂ := l5N12 qc s / (qc ^ 2 * s)
  let A_c := -2 * a₁₂ + a₀₁ * a₀₂ - (4 - a₀₁ ^ 2) * (qc - 2) / qc
  let B_c := -((4 - a₀₁ ^ 2) * (((qc - 2) * a₀₁ + qc * a₀₂ - 2 * (qc - 1) * a₀₃ +
    4 * (qc - 1)) / qc) + a₀₁ * a₁₂ * a₀₃ - 2 * a₀₂ * a₀₃)
  have hquad : A_c * a₁₃ - B_c = 0 := by
    rw [← hq0123, quadRatioPoly_apply]
    dsimp only [A_c, B_c]
    ring
  have hU : l5U qc s L ≠ 0 := mul_ne_zero (mul_ne_zero hq hs) hL_ne
  have hV : l5V qc s ≠ 0 := mul_ne_zero hq1 hs1
  have hA_id : A_c = 16 * (qc * s - 1) * (qc ^ 2 * s - 1) * l5W qc s /
      (qc ^ 2 * s * l5U qc s L ^ 2) := by
    dsimp only [A_c, a₀₁, a₀₂, a₁₂, l5U]
    field_simp
    dsimp only [l5N01, l5N02, l5N12, l5W]
    rw [hL]
    ring
  have hB_id : B_c = 16 * (qc * s - 1) * (qc ^ 2 * s - 1) * l5H0c qc s /
      (qc ^ 2 * s * l5U qc s L ^ 3 * l5V qc s) := by
    dsimp only [B_c, a₀₁, a₀₂, a₀₃, a₁₂, l5U, l5V]
    field_simp
    dsimp only [l5N01, l5N02, l5N12, l5N03, l5H0c]
    rw [hL]
    ring
  have hA_ne : 16 * (qc * s - 1) * (qc ^ 2 * s - 1) * l5W qc s /
      (qc ^ 2 * s * l5U qc s L ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hqs1) hq2s1) hW)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hs) (pow_ne_zero 2 hU))
  rw [hA_id, hB_id] at hquad
  have hdiv : a₁₃ = (16 * (qc * s - 1) * (qc ^ 2 * s - 1) * l5H0c qc s /
      (qc ^ 2 * s * l5U qc s L ^ 3 * l5V qc s)) /
      (16 * (qc * s - 1) * (qc ^ 2 * s - 1) * l5W qc s / (qc ^ 2 * s * l5U qc s L ^ 2)) :=
    eq_div_of_mul_eq hA_ne (by rw [mul_comm]; exact sub_eq_zero.mp hquad)
  rw [hdiv]
  field_simp

private lemma l5_hg013_alg {qc s L : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hq1 : qc - 1 ≠ 0)
    (hs1 : s - 1 ≠ 0) (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2) (hW : l5W qc s ≠ 0)
    (hg : triRatioPoly (l5N01 qc s / l5U qc s L)
      (l5H0c qc s / (l5U qc s L * l5V qc s * l5W qc s))
      (l5N03 qc s / (qc * l5U qc s L * l5V qc s)) = 0) :
    128 * (qc * s - 1) ^ 3 * (qc ^ 2 * s - 1) ^ 2 * l5f3 qc s = 0 := by
  have hU : l5U qc s L ≠ 0 := mul_ne_zero (mul_ne_zero hq hs) hL_ne
  have hV : l5V qc s ≠ 0 := mul_ne_zero hq1 hs1
  let K := qc * l5U qc s L ^ 3 * l5V qc s ^ 2 * l5W qc s ^ 2
  have hmul : K * triRatioPoly (l5N01 qc s / l5U qc s L)
      (l5H0c qc s / (l5U qc s L * l5V qc s * l5W qc s))
      (l5N03 qc s / (qc * l5U qc s L * l5V qc s)) = 0 := by
    rw [hg, mul_zero]
  rw [triRatioPoly_apply] at hmul
  have ht1 : K * (l5N01 qc s / l5U qc s L) ^ 2 =
      qc * l5U qc s L * l5V qc s ^ 2 * l5W qc s ^ 2 * l5N01 qc s ^ 2 := by
    dsimp only [K]; field_simp
  have ht2 : K * (l5H0c qc s / (l5U qc s L * l5V qc s * l5W qc s)) ^ 2 =
      qc * l5U qc s L * l5H0c qc s ^ 2 := by
    dsimp only [K]; field_simp
  have ht3 : K * (l5N03 qc s / (qc * l5U qc s L * l5V qc s)) ^ 2 =
      s * L * l5W qc s ^ 2 * l5N03 qc s ^ 2 := by
    dsimp only [K]; rw [show l5U qc s L = qc * s * L from rfl]; field_simp
  have ht4 : K * ((l5N01 qc s / l5U qc s L) *
      (l5H0c qc s / (l5U qc s L * l5V qc s * l5W qc s)) *
      (l5N03 qc s / (qc * l5U qc s L * l5V qc s))) =
      l5W qc s * l5N01 qc s * l5N03 qc s * l5H0c qc s := by
    dsimp only [K]; field_simp
  have hcomb : qc * l5U qc s L * l5V qc s ^ 2 * l5W qc s ^ 2 * l5N01 qc s ^ 2 +
      s * L * l5W qc s ^ 2 * l5N03 qc s ^ 2 + qc * l5U qc s L * l5H0c qc s ^ 2 -
      l5W qc s * l5N01 qc s * l5N03 qc s * l5H0c qc s - 4 * K = 0 := by
    linear_combination hmul - ht1 - ht2 - ht3 + ht4
  dsimp only [K, l5U, l5V, l5W, l5N01, l5N03, l5H0c, l5f3] at hcomb ⊢
  rw [hL] at hcomb
  linear_combination hcomb

private lemma l5_ha03_eq_alg {qc s L a₀₃ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hq1 : qc - 1 ≠ 0)
    (hs1 : s - 1 ≠ 0) (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2)
    (hcomb : (qc - 1) * (qc - 2) * s * (l5N01 qc s / l5U qc s L) +
      qc * (qc - 1) * s * (l5N02 qc s / (qc * L)) -
      qc * (qc - 2) * s / 2 * (l5N12 qc s / (qc ^ 2 * s)) -
      2 * (qc - 1) ^ 2 * (s - 1) * a₀₃ +
      ((3 * qc ^ 2 - 2 * qc) * s - 4 * (qc - 1) ^ 2 - 2) = 0) :
    a₀₃ = 2 := by
  dsimp only [l5U] at hcomb
  field_simp at hcomb
  have hfac : -2 * (a₀₃ - 2) * (qc - 1) ^ 2 * (s - 1) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hq) hL_ne)
    rw [mul_zero]
    dsimp only [l5N01, l5N02, l5N12] at hcomb
    rw [hL] at hcomb ⊢
    linear_combination hcomb
  have hprod : (-2 : ℂ) * (qc - 1) ^ 2 * (s - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq1)) hs1
  have hsub : a₀₃ - 2 = 0 := by
    by_contra hne
    exact hprod (mul_left_cancel₀ hne (by linear_combination hfac))
  exact sub_eq_zero.mp hsub

private lemma l5_w2_param_alg {qc s L w₁ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hqs1 : qc * s - 1 ≠ 0)
    (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2)
    (hw1 : w₁ ^ 2 = l5N01 qc s / (L * (qc * s)) * w₁ - 1) :
    (l5N12 qc s / (qc ^ 2 * s) * w₁ - l5N02 qc s / (qc * L)) *
      (-((qc - 1) * (qc * s) * w₁ + qc * s + qc - 2) / ((qc * s - 1) * qc)) =
      w₁ ^ 2 - 1 := by
  field_simp
  ring_nf
  rw [hw1]
  field_simp
  dsimp only [l5N01, l5N02, l5N12]
  rw [hL]
  ring

/-- Lemma 5 (algebraic elimination step): for any $q \ge 4$, $m \ge 2$,
and any common zero `x` of `schemeIdealThree q m`, we have `symLookup x 0 2 = paramA02 q m`
and `symLookup x 0 3 = 2`. -/
theorem lemma5_a02_a03 {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {x : PairIdx5 → ℂ}
    (hx : ∀ f ∈ schemeIdealThree q m, MvPolynomial.eval x f = 0) :
    symLookup x 0 2 = paramA02 q m ∧ symLookup x 0 3 = 2 := by
  obtain ⟨hx1, ha01⟩ := eval_mem_schemeIdealThree_iff.mp hx
  obtain ⟨hx0, ha04⟩ := eval_mem_schemeIdealOne_iff.mp hx1
  obtain ⟨hg, hh, he⟩ := eval_mem_schemeIdeal_iff.mp hx0
  have ha12 : symLookup x 1 2 = paramA12 q m := lemma3_a12 hq hx1
  have ha14 : symLookup x 1 4 = symLookup x 0 1 := by
    have h := hg 0 1 4 (by decide) (by decide)
    rw [triRatioPoly_apply, ha04] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h))
  have ha24 : symLookup x 2 4 = symLookup x 0 2 := by
    have h := hg 0 2 4 (by decide) (by decide)
    rw [triRatioPoly_apply, ha04] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h))
  have ha34 : symLookup x 3 4 = symLookup x 0 3 := by
    have h := hg 0 3 4 (by decide) (by decide)
    rw [triRatioPoly_apply, ha04] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h))
  obtain ⟨hq0, hs_ne, hr_ne, hq1_ne, hs1_ne, hqs_sub1_ne, hq2s_sub1_ne, hlin_ne⟩ :=
    l5_denom_ne_zero hq hm
  have hqr : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsr : (16 : ℝ) ≤ (q : ℝ) ^ (2 * m - 2) := pow_two_mul_sub_two_ge hq hm
  have h2m2_eq : (q : ℂ) ^ (2 * m - 2) = (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) := by
    push_cast; rfl
  let s : ℂ := (q : ℂ) ^ (2 * m - 2)
  let L : ℂ := (q : ℂ) * s + (q : ℂ) - 2
  have hL_ne : L ≠ 0 := hlin_ne
  have hL_eq : L = (q : ℂ) * s + (q : ℂ) - 2 := rfl
  have hU_ne : l5U (q : ℂ) s L ≠ 0 := mul_ne_zero (mul_ne_zero hq0 hs_ne) hL_ne
  have hD02_ne : (q : ℂ) * L ≠ 0 := mul_ne_zero hq0 hL_ne
  have hDoth_ne : (q : ℂ) ^ 2 * s * l5U (q : ℂ) s L ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) hs_ne) hU_ne
  have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * s := qpow_two_m_eq hm
  have h2m1 : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * s := qpow_two_m_sub_one_eq hm
  have h4m2 : (q : ℂ) ^ (4 * m - 2) = (q : ℂ) ^ 2 * s ^ 2 := qpow_four_m_sub_two_eq hm
  have ha01_eq : symLookup x 0 1 = l5N01 (q : ℂ) s / l5U (q : ℂ) s L := by
    rw [ha01, paramA01_def, h4m2, h2m1]
    dsimp only [l5N01, l5U, L]; ring
  have ha12_eq : symLookup x 1 2 = l5N12 (q : ℂ) s / ((q : ℂ) ^ 2 * s) := by
    rw [ha12, paramA12_def, h2m]; rfl
  have h012_fac := l5_g012_alg hq0 hs_ne hL_ne hL_eq (by
    have h012 := hg 0 1 2 (by decide) (by decide)
    rwa [ha01_eq, ha12_eq] at h012)
  have hcomb : ((q : ℂ) ^ (m - 1) - 1) * schemeTypeIIPoly q m 1 (symLookup x) -
      ((q : ℂ) ^ (m - 1) + 1) * schemeTypeIIPoly q m 2 (symLookup x) = 0 := by
    rw [he 1 (by decide), he 2 (by decide), mul_zero, mul_zero, sub_zero]
  rw [comb12_eq hm ha04 ha14 ha24 ha34] at hcomb
  have ha02_eq : symLookup x 0 2 = paramA02 q m := by
    by_cases h02 : (q : ℂ) * L * symLookup x 0 2 - l5N02 (q : ℂ) s = 0
    · rw [paramA02_def, h2m, h2m1]
      apply eq_div_of_mul_eq hD02_ne
      rw [mul_comm]
      dsimp only [l5N02, L] at h02 ⊢
      linear_combination h02
    · exfalso
      have hoth0 : (q : ℂ) ^ 2 * s * l5U (q : ℂ) s L * symLookup x 0 2 -
          (l5N01 (q : ℂ) s * l5N12 (q : ℂ) s - l5N02 (q : ℂ) s * (q : ℂ) ^ 2 * s ^ 2) = 0 :=
        (mul_eq_zero.mp h012_fac).resolve_left h02
      have ha02_oth : symLookup x 0 2 =
          (l5N01 (q : ℂ) s * l5N12 (q : ℂ) s - l5N02 (q : ℂ) s * (q : ℂ) ^ 2 * s ^ 2) /
            ((q : ℂ) ^ 2 * s * l5U (q : ℂ) s L) := by
        apply eq_div_of_mul_eq hDoth_ne
        rw [mul_comm]
        exact sub_eq_zero.mp hoth0
      have ha03_oth := l5_a03_oth_alg hq0 hs_ne hq1_ne hs1_ne hL_ne hL_eq ha02_oth (by
        rwa [ha01_eq, ha12_eq] at hcomb)
      have hdiff : schemeTypeIIPoly q m 1 (symLookup x) -
          schemeTypeIIPoly q m 2 (symLookup x) = 0 := by
        rw [he 1 (by decide), he 2 (by decide), sub_zero]
      rw [diff12_eq hm ha14 ha24 ha34] at hdiff
      have ha23_oth : symLookup x 2 3 =
          (((q : ℂ) - 2) * symLookup x 0 1 + (q : ℂ) * symLookup x 0 2 -
            2 * ((q : ℂ) - 1) * symLookup x 0 3 - ((q : ℂ) - 2) * symLookup x 1 3 +
            4 * ((q : ℂ) - 1)) / (q : ℂ) := by
        apply eq_div_of_mul_eq hq0
        have hfac0 : ((q : ℂ) - 2) * symLookup x 0 1 + (q : ℂ) * symLookup x 0 2 -
            2 * ((q : ℂ) - 1) * symLookup x 0 3 - ((q : ℂ) - 2) * symLookup x 1 3 -
            (q : ℂ) * symLookup x 2 3 + 4 * ((q : ℂ) - 1) = 0 := by
          apply mul_left_cancel₀ (mul_ne_zero hr_ne hq1_ne)
          rw [mul_zero]
          linear_combination hdiff
        linear_combination -hfac0
      have hW_ne : l5W (q : ℂ) s ≠ 0 := by
        dsimp only [l5W, s]
        rw [h2m2_eq, show 3 * (q : ℂ) ^ 2 * (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) ^ 2 -
            (q : ℂ) ^ 2 * (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) -
            6 * (q : ℂ) * (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) + 4 =
          ((3 * (q : ℝ) ^ 2 * ((q : ℝ) ^ (2 * m - 2)) ^ 2 -
            (q : ℝ) ^ 2 * (q : ℝ) ^ (2 * m - 2) -
            6 * (q : ℝ) * (q : ℝ) ^ (2 * m - 2) + 4 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (W_pos_real hqr hsr))
      have ha13_oth := l5_a13_oth_alg hq0 hs_ne hq1_ne hs1_ne hL_ne hL_eq hqs_sub1_ne
        hq2s_sub1_ne hW_ne (by
          have hq0123 := hh 0 1 2 3 (by decide) (by decide) (by decide)
          rwa [ha23_oth, ha01_eq, ha02_oth, ha03_oth, ha12_eq] at hq0123)
      have hf3_zero := l5_hg013_alg hq0 hs_ne hq1_ne hs1_ne hL_ne hL_eq hW_ne (by
        have hg013 := hg 0 1 3 (by decide) (by decide)
        rwa [ha01_eq, ha03_oth, ha13_oth] at hg013)
      have hf3_ne : l5f3 (q : ℂ) s ≠ 0 := by
        dsimp only [l5f3, s]
        rw [h2m2_eq]
        have hf3c : (((q : ℂ) + 1) * (2 * (q : ℂ) - 1) * (q : ℂ) ^ 4 *
            (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) ^ 5 +
            (2 * (q : ℂ) + 1) * ((q : ℂ) ^ 2 - 7 * (q : ℂ) + 4) * (q : ℂ) ^ 3 *
              (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) ^ 4 +
            (5 * (q : ℂ) ^ 3 + 27 * (q : ℂ) ^ 2 - 22 * (q : ℂ) - 4) * (q : ℂ) ^ 2 *
              (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) ^ 3 -
            ((q : ℂ) ^ 3 + 11 * (q : ℂ) ^ 2 + 46 * (q : ℂ) - 56) * (q : ℂ) ^ 2 *
              (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) ^ 2 +
            8 * ((q : ℂ) + 6) * ((q : ℂ) - 1) * (q : ℂ) *
              (((q : ℝ) ^ (2 * m - 2) : ℝ) : ℂ) - 16 * (q : ℂ) + 16) =
          ((((q : ℝ) + 1) * (2 * (q : ℝ) - 1) * (q : ℝ) ^ 4 *
              ((q : ℝ) ^ (2 * m - 2)) ^ 5 +
            (2 * (q : ℝ) + 1) * ((q : ℝ) ^ 2 - 7 * (q : ℝ) + 4) * (q : ℝ) ^ 3 *
              ((q : ℝ) ^ (2 * m - 2)) ^ 4 +
            (5 * (q : ℝ) ^ 3 + 27 * (q : ℝ) ^ 2 - 22 * (q : ℝ) - 4) * (q : ℝ) ^ 2 *
              ((q : ℝ) ^ (2 * m - 2)) ^ 3 -
            ((q : ℝ) ^ 3 + 11 * (q : ℝ) ^ 2 + 46 * (q : ℝ) - 56) * (q : ℝ) ^ 2 *
              ((q : ℝ) ^ (2 * m - 2)) ^ 2 +
            8 * ((q : ℝ) + 6) * ((q : ℝ) - 1) * (q : ℝ) * (q : ℝ) ^ (2 * m - 2) -
            16 * (q : ℝ) + 16 : ℝ) : ℂ) := by push_cast; rfl
        rw [hf3c]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (f3_pos_real hqr hsr))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hqs_sub1_ne))
        (pow_ne_zero 2 hq2s_sub1_ne)) hf3_ne hf3_zero
  have ha03_eq : symLookup x 0 3 = 2 := l5_ha03_eq_alg hq0 hs_ne hq1_ne hs1_ne hL_ne hL_eq (by
    have ha02_val : symLookup x 0 2 = l5N02 (q : ℂ) s / ((q : ℂ) * L) := by
      rw [ha02_eq, paramA02_def, h2m, h2m1]; rfl
    rwa [ha01_eq, ha02_val, ha12_eq] at hcomb)
  exact ⟨ha02_eq, ha03_eq⟩

/-- Lemma 5: under the standing hypotheses ($q \ge 4$, $m \ge 2$,
$w_0 = w_4 = 1$, nowhere-zero $w$, and common zero of `schemeIdealOne q m`) and
`pairRatioSum w 0 1 = paramA01 q m`, `(w 2, w 3)` is given by Theorem 1(ii). -/
theorem lemma5_caseTwo {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) {w : Fin 5 → ℂ}
    (hw₀ : w 0 = 1) (hw₄ : w 4 = 1) (hw_ne : ∀ i, w i ≠ 0)
    (hx : ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval (pairRatioTuple w) f = 0)
    (ha₀₁ : pairRatioSum w 0 1 = paramA01 q m) :
    w 2 = paramW2 q m (w 1) ∧ w 3 = 1 := by
  have hx0 : ∀ f ∈ schemeIdeal q m, MvPolynomial.eval (pairRatioTuple w) f = 0 :=
    (eval_mem_schemeIdealOne_iff.mp hx).1
  have ha₀₄ : symLookup (pairRatioTuple w) 0 4 = 2 := by
    rw [symLookup_pairRatioTuple hw_ne, pairRatioSum_apply, hw₀, hw₄]; norm_num
  have hx1 : ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval (pairRatioTuple w) f = 0 :=
    eval_mem_schemeIdealOne_iff.mpr ⟨hx0, ha₀₄⟩
  have hx3 : ∀ f ∈ schemeIdealThree q m, MvPolynomial.eval (pairRatioTuple w) f = 0 :=
    eval_mem_schemeIdealThree_iff.mpr ⟨hx1, by rwa [symLookup_pairRatioTuple hw_ne]⟩
  obtain ⟨ha₀₂, ha₀₃⟩ := lemma5_a02_a03 hq hm hx3
  rw [symLookup_pairRatioTuple hw_ne] at ha₀₂ ha₀₃
  have hw₃ : w 3 = 1 := by
    rw [pairRatioSum_apply, hw₀, one_div, div_one] at ha₀₃
    have h3 := congr_arg (· * w 3) ha₀₃
    field_simp [hw_ne 3] at h3
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h3))
  have ha₁₂ : pairRatioSum w 1 2 = paramA12 q m := lemma3_a12_pairRatioSum hq hw_ne hx1
  have hmul_w2 : (paramA12 q m * w 1 - paramA02 q m) * w 2 = w 1 ^ 2 - 1 := by
    rw [← ha₁₂, ← ha₀₂, pairRatioSum_apply, pairRatioSum_apply, hw₀]
    field_simp [hw_ne 1, hw_ne 2]
    ring
  have hw1_sq : w 1 ^ 2 = paramA01 q m * w 1 - 1 := by
    rw [pairRatioSum_apply, hw₀, one_div, div_one] at ha₀₁
    have h1 := congr_arg (· * w 1) ha₀₁
    field_simp [hw_ne 1] at h1
    linear_combination h1
  obtain ⟨hq0, hs_ne, _, _, _, hqs_sub1_ne, _, hlin_ne⟩ := l5_denom_ne_zero hq hm
  have hmul_param : (paramA12 q m * w 1 - paramA02 q m) * paramW2 q m (w 1) = w 1 ^ 2 - 1 := by
    let s : ℂ := (q : ℂ) ^ (2 * m - 2)
    let L : ℂ := (q : ℂ) * s + (q : ℂ) - 2
    have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * s := qpow_two_m_eq hm
    have h2m1 : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * s := qpow_two_m_sub_one_eq hm
    have h4m2 : (q : ℂ) ^ (4 * m - 2) = (q : ℂ) ^ 2 * s ^ 2 := qpow_four_m_sub_two_eq hm
    have hw1_s : w 1 ^ 2 = l5N01 (q : ℂ) s / (L * ((q : ℂ) * s)) * w 1 - 1 := by
      rw [hw1_sq, paramA01_def, h4m2, h2m1]; rfl
    rw [paramA12_def, paramA02_def, paramW2_def, h2m, h2m1]
    exact l5_w2_param_alg hq0 hs_ne hqs_sub1_ne hlin_ne rfl hw1_s
  obtain ⟨ha01_im, ha01_pos, ha01_lt⟩ := paramA01_re_bounds hq hm
  obtain ⟨ha12_im, _, ha12_neg⟩ := paramA12_re_bounds hq hm
  have hw1_im : (w 1).im ≠ 0 := by
    intro him0
    have hre_sq : (w 1).re ^ 2 = (paramA01 q m).re * (w 1).re - 1 := by
      have hre := congr_arg Complex.re hw1_sq
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re, him0, mul_zero, sub_zero,
        ha01_im] at hre
      rw [← sq] at hre
      exact hre
    nlinarith [sq_nonneg ((w 1).re - (paramA01 q m).re / 2)]
  have hden_ne : paramA12 q m * w 1 - paramA02 q m ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.mul_im, ha12_im, zero_mul, add_zero, paramA02_im_eq_zero,
      sub_zero, Complex.zero_im] at him
    exact (mul_ne_zero (ne_of_lt ha12_neg) hw1_im) him
  exact ⟨mul_left_cancel₀ hden_ne (hmul_w2.trans hmul_param.symm), hw₃⟩

end LemmaFive

/-! ### Section 6: Main Classification Theorem (Theorem 1) -/

section TheoremOne

open IsSymmAssociationScheme.IsPrimitiveIdempotentBasis
  (isHadamard_of_typeII_sum_adj_of_norm_eq_one)

private lemma schemeTypeIIPoly_three_eq {q m : ℕ} (hm : 2 ≤ m) (a : Fin 5 → Fin 5 → ℂ) :
    let qc : ℂ := q
    let r : ℂ := qc ^ (m - 1)
    let s : ℂ := qc ^ (2 * m - 2)
    schemeTypeIIPoly q m 3 a =
      1 * (qc * r / 2) * a 0 1 + 1 * (-qc * r / 2) * a 0 2 - a 0 4 +
        (qc * r / 2) * (-qc * r / 2) * a 1 2 - (qc * r / 2) * a 1 4 -
        (-qc * r / 2) * a 2 4 +
        (1 + (qc * r / 2) ^ 2 + (-qc * r / 2) ^ 2 + (-1) ^ 2 - (qc ^ 2 * s - 1)) := by
  rw [schemeTypeIIPoly_expand hm]
  simp only [sympTraceEigenmatrix_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, qpow_m_split hm]
  ring

private lemma schemeTypeIIPoly_four_eq {q m : ℕ} (hm : 2 ≤ m) (a : Fin 5 → Fin 5 → ℂ) :
    let qc : ℂ := q
    let r : ℂ := qc ^ (m - 1)
    let s : ℂ := qc ^ (2 * m - 2)
    schemeTypeIIPoly q m 4 a =
      1 * (-qc * r / 2) * a 0 1 + 1 * (qc * r / 2) * a 0 2 - a 0 4 +
        (-qc * r / 2) * (qc * r / 2) * a 1 2 - (-qc * r / 2) * a 1 4 -
        (qc * r / 2) * a 2 4 +
        (1 + (-qc * r / 2) ^ 2 + (qc * r / 2) ^ 2 + (-1) ^ 2 - (qc ^ 2 * s - 1)) := by
  rw [schemeTypeIIPoly_expand hm]
  simp only [sympTraceEigenmatrix_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, qpow_m_split hm]
  ring

private lemma pairRatioTuple_mem_schemeIdealOne_of_isHadamard {X : Type*} [Fintype X]
    [DecidableEq X] {A E : Fin 5 → Matrix X X ℂ}
    (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {w : Fin 5 → ℂ} (hw₀ : w 0 = 1) (hw₄ : w 4 = 1) (hw_ne : ∀ i, w i ≠ 0)
    (hW : (schemeMatrix w A).IsHadamard) :
    ∀ f ∈ schemeIdealOne q m, MvPolynomial.eval (pairRatioTuple w) f = 0 := by
  have hT : (∑ i : Fin 5, w i • A i).IsTypeII := by
    rw [← schemeMatrix_def]
    exact hW.isTypeII
  have he_sum := (IsSymmAssociationScheme.IsPrimitiveIdempotentBasis.typeII_sum_adj_iff hS hE
    hw_ne).mp hT
  have hcard : (Fintype.card X : ℂ) = (q : ℂ) ^ (2 * m) - 1 :=
    (card_eq_of_firstEigenmatrix hS hE hm hP).1
  have he : ∀ k : Fin 5, k ≠ 0 → schemeTypeIIPoly q m k (symLookup (pairRatioTuple w)) = 0 := by
    intro k hk
    have hk' := he_sum k hk
    rw [hP, hcard] at hk'
    rw [schemeTypeIIPoly_apply, typeIIPoly_apply]
    have hsum : (∑ i : Fin 5, ∑ j : Fin 5 with i < j,
        sympTraceEigenmatrix q m k i * sympTraceEigenmatrix q m k j *
          symLookup (pairRatioTuple w) i j) =
        ∑ i : Fin 5, ∑ j : Fin 5 with i < j,
          sympTraceEigenmatrix q m k i * sympTraceEigenmatrix q m k j * pairRatioSum w i j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [symLookup_pairRatioTuple hw_ne]
    rwa [hsum]
  have hx0 : ∀ f ∈ schemeIdeal q m, MvPolynomial.eval (pairRatioTuple w) f = 0 := by
    rw [eval_mem_schemeIdeal_iff]
    refine ⟨fun i j k _ _ ↦ ?_, fun i j k l _ _ _ ↦ ?_, he⟩
    · simp only [symLookup_pairRatioTuple hw_ne]
      exact pairRatioSum_triRatioPoly_eq_zero (hw_ne i) (hw_ne j) (hw_ne k)
    · simp only [symLookup_pairRatioTuple hw_ne]
      exact pairRatioSum_quadRatioPoly_eq_zero (hw_ne i) (hw_ne j) (hw_ne k) (hw_ne l)
  refine eval_mem_schemeIdealOne_iff.mpr ⟨hx0, ?_⟩
  rw [symLookup_pairRatioTuple hw_ne, pairRatioSum_apply, hw₀, hw₄]
  norm_num

private lemma caseOne_e1_alg {qc r s : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hrs : r ^ 2 = s) :
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * ((qc - 2) * r / 2) * 2 + 1 * (qc * r / 2) * a12 +
      1 * (-(qc - 1) * (r + 1)) * 2 + 1 * (qc - 2) * 2 +
      ((qc - 2) * r / 2) * (qc * r / 2) * a12 +
      ((qc - 2) * r / 2) * (-(qc - 1) * (r + 1)) * 2 +
      ((qc - 2) * r / 2) * (qc - 2) * 2 +
      (qc * r / 2) * (-(qc - 1) * (r + 1)) * a12 +
      (qc * r / 2) * (qc - 2) * a12 +
      (-(qc - 1) * (r + 1)) * (qc - 2) * 2 +
      (1 + ((qc - 2) * r / 2) ^ 2 + (qc * r / 2) ^ 2 +
        (-(qc - 1) * (r + 1)) ^ 2 + (qc - 2) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5N12]
  field_simp
  ring_nf
  rw [hrs]
  ring

private lemma caseOne_e2_alg {qc r s : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hrs : r ^ 2 = s) :
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * (-(qc - 2) * r / 2) * 2 + 1 * (-qc * r / 2) * a12 +
      1 * ((qc - 1) * (r - 1)) * 2 + 1 * (qc - 2) * 2 +
      (-(qc - 2) * r / 2) * (-qc * r / 2) * a12 +
      (-(qc - 2) * r / 2) * ((qc - 1) * (r - 1)) * 2 +
      (-(qc - 2) * r / 2) * (qc - 2) * 2 +
      (-qc * r / 2) * ((qc - 1) * (r - 1)) * a12 +
      (-qc * r / 2) * (qc - 2) * a12 +
      ((qc - 1) * (r - 1)) * (qc - 2) * 2 +
      (1 + (-(qc - 2) * r / 2) ^ 2 + (-qc * r / 2) ^ 2 +
        ((qc - 1) * (r - 1)) ^ 2 + (qc - 2) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5N12]
  field_simp
  ring_nf
  rw [hrs]
  ring

private lemma caseOne_e3_alg {qc r s : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hrs : r ^ 2 = s) :
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * (qc * r / 2) * 2 + 1 * (-qc * r / 2) * a12 - 2 +
      (qc * r / 2) * (-qc * r / 2) * a12 - (qc * r / 2) * 2 -
      (-qc * r / 2) * a12 +
      (1 + (qc * r / 2) ^ 2 + (-qc * r / 2) ^ 2 + (-1) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5N12]
  field_simp
  ring_nf
  rw [hrs]
  ring

private lemma caseOne_e4_alg {qc r s : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hrs : r ^ 2 = s) :
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * (-qc * r / 2) * 2 + 1 * (qc * r / 2) * a12 - 2 +
      (-qc * r / 2) * (qc * r / 2) * a12 - (-qc * r / 2) * 2 -
      (qc * r / 2) * a12 +
      (1 + (-qc * r / 2) ^ 2 + (qc * r / 2) ^ 2 + (-1) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5N12]
  field_simp
  ring_nf
  rw [hrs]
  ring

private lemma caseTwo_w2_sq_alg {qc s L w₁ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hqs1 : qc * s - 1 ≠ 0)
    (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2)
    (hw1 : w₁ ^ 2 = l5N01 qc s / (L * (qc * s)) * w₁ - 1) :
    (-((qc - 1) * (qc * s) * w₁ + qc * s + qc - 2) / ((qc * s - 1) * qc)) ^ 2 -
      l5N02 qc s / (qc * L) *
        (-((qc - 1) * (qc * s) * w₁ + qc * s + qc - 2) / ((qc * s - 1) * qc)) + 1 = 0 := by
  field_simp
  ring_nf
  rw [hw1]
  field_simp
  dsimp only [l5N01, l5N02]
  rw [hL]
  ring

private lemma caseTwo_a12_alg {qc s L D w₁ : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0) (hw1_ne : w₁ ≠ 0)
    (hqs1 : qc * s - 1 ≠ 0) (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2)
    (hD_ne : D ≠ 0) (hD : D = -((qc - 1) * (qc * s) * w₁ + qc * s + qc - 2))
    (hw1 : w₁ ^ 2 = l5N01 qc s / (L * (qc * s)) * w₁ - 1) :
    let w₂ := D / ((qc * s - 1) * qc)
    w₁ / w₂ + w₂ / w₁ = l5N12 qc s / (qc ^ 2 * s) := by
  field_simp
  rw [hD]
  ring_nf
  rw [hw1]
  field_simp
  dsimp only [l5N01, l5N12]
  rw [hL]
  ring

private lemma caseTwo_e1_alg {qc r s L : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0)
    (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2) (hrs : r ^ 2 = s) :
    let a01 := l5N01 qc s / l5U qc s L
    let a02 := l5N02 qc s / (qc * L)
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * ((qc - 2) * r / 2) * a01 + 1 * (qc * r / 2) * a02 +
      1 * (-(qc - 1) * (r + 1)) * 2 + 1 * (qc - 2) * 2 +
      ((qc - 2) * r / 2) * (qc * r / 2) * a12 +
      ((qc - 2) * r / 2) * (-(qc - 1) * (r + 1)) * a01 +
      ((qc - 2) * r / 2) * (qc - 2) * a01 +
      (qc * r / 2) * (-(qc - 1) * (r + 1)) * a02 +
      (qc * r / 2) * (qc - 2) * a02 +
      (-(qc - 1) * (r + 1)) * (qc - 2) * 2 +
      (1 + ((qc - 2) * r / 2) ^ 2 + (qc * r / 2) ^ 2 +
        (-(qc - 1) * (r + 1)) ^ 2 + (qc - 2) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5U]
  field_simp
  dsimp only [l5N01, l5N02, l5N12]
  rw [hL]
  ring_nf
  rw [hrs]
  ring

private lemma caseTwo_e2_alg {qc r s L : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0)
    (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2) (hrs : r ^ 2 = s) :
    let a01 := l5N01 qc s / l5U qc s L
    let a02 := l5N02 qc s / (qc * L)
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * (-(qc - 2) * r / 2) * a01 + 1 * (-qc * r / 2) * a02 +
      1 * ((qc - 1) * (r - 1)) * 2 + 1 * (qc - 2) * 2 +
      (-(qc - 2) * r / 2) * (-qc * r / 2) * a12 +
      (-(qc - 2) * r / 2) * ((qc - 1) * (r - 1)) * a01 +
      (-(qc - 2) * r / 2) * (qc - 2) * a01 +
      (-qc * r / 2) * ((qc - 1) * (r - 1)) * a02 +
      (-qc * r / 2) * (qc - 2) * a02 +
      ((qc - 1) * (r - 1)) * (qc - 2) * 2 +
      (1 + (-(qc - 2) * r / 2) ^ 2 + (-qc * r / 2) ^ 2 +
        ((qc - 1) * (r - 1)) ^ 2 + (qc - 2) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5U]
  field_simp
  dsimp only [l5N01, l5N02, l5N12]
  rw [hL]
  ring_nf
  rw [hrs]
  ring

private lemma caseTwo_e3_alg {qc r s L : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0)
    (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2) (hrs : r ^ 2 = s) :
    let a01 := l5N01 qc s / l5U qc s L
    let a02 := l5N02 qc s / (qc * L)
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * (qc * r / 2) * a01 + 1 * (-qc * r / 2) * a02 - 2 +
      (qc * r / 2) * (-qc * r / 2) * a12 - (qc * r / 2) * a01 -
      (-qc * r / 2) * a02 +
      (1 + (qc * r / 2) ^ 2 + (-qc * r / 2) ^ 2 + (-1) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5U]
  field_simp
  dsimp only [l5N01, l5N02, l5N12]
  rw [hL]
  ring_nf
  rw [hrs]
  ring

private lemma caseTwo_e4_alg {qc r s L : ℂ} (hq : qc ≠ 0) (hs : s ≠ 0)
    (hL_ne : L ≠ 0) (hL : L = qc * s + qc - 2) (hrs : r ^ 2 = s) :
    let a01 := l5N01 qc s / l5U qc s L
    let a02 := l5N02 qc s / (qc * L)
    let a12 := l5N12 qc s / (qc ^ 2 * s)
    1 * (-qc * r / 2) * a01 + 1 * (qc * r / 2) * a02 - 2 +
      (-qc * r / 2) * (qc * r / 2) * a12 - (-qc * r / 2) * a01 -
      (qc * r / 2) * a02 +
      (1 + (-qc * r / 2) ^ 2 + (qc * r / 2) ^ 2 + (-1) ^ 2 - (qc ^ 2 * s - 1)) = 0 := by
  dsimp only [l5U]
  field_simp
  dsimp only [l5N01, l5N02, l5N12]
  rw [hL]
  ring_nf
  rw [hrs]
  ring

/-- Backward direction of Theorem 1(i): without assuming `∀ i, w i ≠ 0`,
the Case (i) parameter equations imply `(schemeMatrix w A).IsHadamard`. -/
theorem isHadamard_of_caseOne {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {w : Fin 5 → ℂ} (hw₀ : w 0 = 1) (hw₄ : w 4 = 1) (hw₁ : w 1 = 1)
    (hw₂ : w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0)
    (hw₃ : w 3 = 1) :
    (schemeMatrix w A).IsHadamard := by
  have hw₂_ne : w 2 ≠ 0 := by
    intro h0
    rw [h0] at hw₂
    norm_num at hw₂
  have hw_ne : ∀ i : Fin 5, w i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hw₀, hw₁, hw₂_ne, hw₃, hw₄]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqp : (q : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hq0
  have hw₂' : (q : ℂ) ^ (2 * m) * w 2 ^ 2 + 2 * ((q : ℂ) ^ (2 * m) - 2) * w 2 +
      (q : ℂ) ^ (2 * m) = 0 := by
    calc (q : ℂ) ^ (2 * m) * w 2 ^ 2 + 2 * ((q : ℂ) ^ (2 * m) - 2) * w 2 + (q : ℂ) ^ (2 * m)
        = (q : ℂ) ^ (2 * m) *
            (w 2 ^ 2 + 2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m) * w 2 + 1) := by
          rw [mul_add, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hqp]
      _ = 0 := by rw [hw₂, mul_zero]
  have ha12 : pairRatioSum w 1 2 = paramA12 q m := by
    rw [pairRatioSum_apply, hw₁, one_div, div_one, paramA12_def]
    apply eq_div_of_mul_eq hqp
    field_simp [hw₂_ne]
    linear_combination hw₂'
  have h01 : pairRatioSum w 0 1 = 2 := by rw [pairRatioSum_apply, hw₀, hw₁]; norm_num
  have h02 : pairRatioSum w 0 2 = paramA12 q m := by
    rw [pairRatioSum_apply, hw₀, ← hw₁, ← pairRatioSum_apply, ha12]
  have h03 : pairRatioSum w 0 3 = 2 := by rw [pairRatioSum_apply, hw₀, hw₃]; norm_num
  have h04 : pairRatioSum w 0 4 = 2 := by rw [pairRatioSum_apply, hw₀, hw₄]; norm_num
  have h13 : pairRatioSum w 1 3 = 2 := by rw [pairRatioSum_apply, hw₁, hw₃]; norm_num
  have h14 : pairRatioSum w 1 4 = 2 := by rw [pairRatioSum_apply, hw₁, hw₄]; norm_num
  have h23 : pairRatioSum w 2 3 = paramA12 q m := by
    rw [pairRatioSum_apply, hw₃, ← hw₁, ← pairRatioSum_apply, pairRatioSum_comm, ha12]
  have h24 : pairRatioSum w 2 4 = paramA12 q m := by
    rw [pairRatioSum_apply, hw₄, ← hw₁, ← pairRatioSum_apply, pairRatioSum_comm, ha12]
  have h34 : pairRatioSum w 3 4 = 2 := by rw [pairRatioSum_apply, hw₃, hw₄]; norm_num
  have him : ∀ i j : Fin 5, i ≠ j → (pairRatioSum w i j).im = 0 := by
    intro i j hij
    have him_lt : ∀ {a b : Fin 5}, a < b → (pairRatioSum w a b).im = 0 := by
      intro a b hab
      rcases fin5_cases' a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases' b with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hab (by decide) |
          (rw [h01]; norm_num) | (rw [h02]; exact (paramA12_re_bounds hq hm).1) |
          (rw [h03]; norm_num) | (rw [h04]; norm_num) |
          (rw [ha12]; exact (paramA12_re_bounds hq hm).1) | (rw [h13]; norm_num) |
          (rw [h14]; norm_num) | (rw [h23]; exact (paramA12_re_bounds hq hm).1) |
          (rw [h24]; exact (paramA12_re_bounds hq hm).1) | (rw [h34]; norm_num)
    rcases lt_or_gt_of_ne hij with h | h
    · exact him_lt h
    · rw [pairRatioSum_comm]; exact him_lt h
  have hre : -2 < (pairRatioSum w 1 2).re ∧ (pairRatioSum w 1 2).re < 2 := by
    rw [ha12]
    obtain ⟨_, h1, h2⟩ := paramA12_re_bounds hq hm
    exact ⟨h1, by linarith⟩
  have hnorm_eq := Matrix.norm_eq_of_pairRatioSum (by decide : (1 : Fin 5) ≠ 2)
    (fun i j _ ↦ ⟨hw_ne i, by rw [← pairRatioSum_apply, pairRatioSum_comm]⟩) him hre
  have hnorm : ∀ i : Fin 5, ‖w i‖ = 1 := fun i ↦ by
    rw [hnorm_eq i 0, hw₀, norm_one]
  have hs_ne : (q : ℂ) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ hq0
  have hrs : ((q : ℂ) ^ (m - 1)) ^ 2 = (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
  have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2) := by
    rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  have ha12s : paramA12 q m = l5N12 (q : ℂ) ((q : ℂ) ^ (2 * m - 2)) /
      ((q : ℂ) ^ 2 * (q : ℂ) ^ (2 * m - 2)) := by
    rw [paramA12_def, h2m]; rfl
  have hsum : ∀ k ≠ (0 : Fin 5),
      (∑ i : Fin 5, ∑ j : Fin 5 with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
        (∑ i : Fin 5, firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) = 0 := by
    intro k hk
    rw [hP, (card_eq_of_firstEigenmatrix hS hE hm hP).1, ← typeIIPoly_apply,
      ← schemeTypeIIPoly_apply]
    rcases fin5_cases' k with rfl | rfl | rfl | rfl | rfl
    · exact (hk rfl).elim
    · rw [schemeTypeIIPoly_one_eq hm, h01, h02, h03, h04, ha12, h13, h14, h23, h24, h34, ha12s]
      exact caseOne_e1_alg hq0 hs_ne hrs
    · rw [schemeTypeIIPoly_two_eq hm, h01, h02, h03, h04, ha12, h13, h14, h23, h24, h34, ha12s]
      exact caseOne_e2_alg hq0 hs_ne hrs
    · rw [schemeTypeIIPoly_three_eq hm, h01, h02, h04, ha12, h14, h24, ha12s]
      exact caseOne_e3_alg hq0 hs_ne hrs
    · rw [schemeTypeIIPoly_four_eq hm, h01, h02, h04, ha12, h14, h24, ha12s]
      exact caseOne_e4_alg hq0 hs_ne hrs
  rw [schemeMatrix_def]
  exact isHadamard_of_typeII_sum_adj_of_norm_eq_one hS hE hnorm hsum

/-- Backward direction of Theorem 1(ii): without assuming `∀ i, w i ≠ 0`,
the Case (ii) parameter equations imply `(schemeMatrix w A).IsHadamard`. -/
theorem isHadamard_of_caseTwo {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {w : Fin 5 → ℂ} (hw₀ : w 0 = 1) (hw₄ : w 4 = 1)
    (hw₁ : w 1 ^ 2 - paramA01 q m * w 1 + 1 = 0)
    (hw₂ : w 2 = paramW2 q m (w 1)) (hw₃ : w 3 = 1) :
    (schemeMatrix w A).IsHadamard := by
  have hw₁_ne : w 1 ≠ 0 := by
    intro h0
    rw [h0] at hw₁
    norm_num at hw₁
  have hw1_sq : w 1 ^ 2 = paramA01 q m * w 1 - 1 := by linear_combination hw₁
  obtain ⟨hq0, hs_ne, _, _, _, hqs_sub1_ne, _, hlin_ne⟩ := l5_denom_ne_zero hq hm
  let s : ℂ := (q : ℂ) ^ (2 * m - 2)
  let L : ℂ := (q : ℂ) * s + (q : ℂ) - 2
  have hL_ne : L ≠ 0 := hlin_ne
  have hL_eq : L = (q : ℂ) * s + (q : ℂ) - 2 := rfl
  have h2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * s := qpow_two_m_eq hm
  have h2m1 : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * s := qpow_two_m_sub_one_eq hm
  have h4m2 : (q : ℂ) ^ (4 * m - 2) = (q : ℂ) ^ 2 * s ^ 2 := qpow_four_m_sub_two_eq hm
  have hw1_s : w 1 ^ 2 = l5N01 (q : ℂ) s / (L * ((q : ℂ) * s)) * w 1 - 1 := by
    rw [hw1_sq, paramA01_def, h4m2, h2m1]; rfl
  have hw₂_sq : w 2 ^ 2 - paramA02 q m * w 2 + 1 = 0 := by
    rw [hw₂, paramW2_def, paramA02_def, h2m, h2m1]
    exact caseTwo_w2_sq_alg hq0 hs_ne hqs_sub1_ne hL_ne hL_eq hw1_s
  have hw₂_ne : w 2 ≠ 0 := by
    intro h0
    rw [h0] at hw₂_sq
    norm_num at hw₂_sq
  have hw_ne : ∀ i : Fin 5, w i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hw₀, hw₁_ne, hw₂_ne, hw₃, hw₄]
  have ha01 : pairRatioSum w 0 1 = paramA01 q m := by
    rw [pairRatioSum_apply, hw₀, one_div, div_one]
    field_simp [hw₁_ne]
    linear_combination hw₁
  have ha02 : pairRatioSum w 0 2 = paramA02 q m := by
    rw [pairRatioSum_apply, hw₀, one_div, div_one]
    field_simp [hw₂_ne]
    linear_combination hw₂_sq
  have ha12 : pairRatioSum w 1 2 = paramA12 q m := by
    rw [pairRatioSum_apply, hw₂, paramW2_def, paramA12_def, h2m, h2m1]
    let D : ℂ := -(((q : ℂ) - 1) * ((q : ℂ) * s) * w 1 + (q : ℂ) * s + (q : ℂ) - 2)
    have hD_ne : D ≠ 0 := by
      intro h0
      rw [hw₂, paramW2_def, h2m1, show -(((q : ℂ) - 1) * ((q : ℂ) * s) * w 1 +
        (q : ℂ) * s + (q : ℂ) - 2) = D from rfl, h0, zero_div] at hw₂_ne
      exact hw₂_ne rfl
    exact caseTwo_a12_alg hq0 hs_ne hw₁_ne hqs_sub1_ne hL_ne hL_eq hD_ne rfl hw1_s
  have ha03 : pairRatioSum w 0 3 = 2 := by rw [pairRatioSum_apply, hw₀, hw₃]; norm_num
  have ha04 : pairRatioSum w 0 4 = 2 := by rw [pairRatioSum_apply, hw₀, hw₄]; norm_num
  have ha13 : pairRatioSum w 1 3 = paramA01 q m := by
    rw [pairRatioSum_apply, hw₃, ← hw₀, ← pairRatioSum_apply, pairRatioSum_comm, ha01]
  have ha14 : pairRatioSum w 1 4 = paramA01 q m := by
    rw [pairRatioSum_apply, hw₄, ← hw₀, ← pairRatioSum_apply, pairRatioSum_comm, ha01]
  have ha23 : pairRatioSum w 2 3 = paramA02 q m := by
    rw [pairRatioSum_apply, hw₃, ← hw₀, ← pairRatioSum_apply, pairRatioSum_comm, ha02]
  have ha24 : pairRatioSum w 2 4 = paramA02 q m := by
    rw [pairRatioSum_apply, hw₄, ← hw₀, ← pairRatioSum_apply, pairRatioSum_comm, ha02]
  have ha34 : pairRatioSum w 3 4 = 2 := by rw [pairRatioSum_apply, hw₃, hw₄]; norm_num
  have him : ∀ i j : Fin 5, i ≠ j → (pairRatioSum w i j).im = 0 := by
    intro i j hij
    have him_lt : ∀ {a b : Fin 5}, a < b → (pairRatioSum w a b).im = 0 := by
      intro a b hab
      rcases fin5_cases' a with rfl | rfl | rfl | rfl | rfl <;>
        rcases fin5_cases' b with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hab (by decide) |
          (rw [ha01]; exact (paramA01_re_bounds hq hm).1) |
          (rw [ha02]; exact paramA02_im_eq_zero) |
          (rw [ha03]; norm_num) | (rw [ha04]; norm_num) |
          (rw [ha12]; exact (paramA12_re_bounds hq hm).1) |
          (rw [ha13]; exact (paramA01_re_bounds hq hm).1) |
          (rw [ha14]; exact (paramA01_re_bounds hq hm).1) |
          (rw [ha23]; exact paramA02_im_eq_zero) |
          (rw [ha24]; exact paramA02_im_eq_zero) | (rw [ha34]; norm_num)
    rcases lt_or_gt_of_ne hij with h | h
    · exact him_lt h
    · rw [pairRatioSum_comm]; exact him_lt h
  have hre : -2 < (pairRatioSum w 0 1).re ∧ (pairRatioSum w 0 1).re < 2 := by
    rw [ha01]
    obtain ⟨_, h1, h2⟩ := paramA01_re_bounds hq hm
    exact ⟨by linarith, h2⟩
  have hnorm_eq := Matrix.norm_eq_of_pairRatioSum (by decide : (0 : Fin 5) ≠ 1)
    (fun i j _ ↦ ⟨hw_ne i, by rw [← pairRatioSum_apply, pairRatioSum_comm]⟩) him hre
  have hnorm : ∀ i : Fin 5, ‖w i‖ = 1 := fun i ↦ by
    rw [hnorm_eq i 0, hw₀, norm_one]
  have hrs : ((q : ℂ) ^ (m - 1)) ^ 2 = s := by
    dsimp only [s]; rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
  have ha01s : paramA01 q m = l5N01 (q : ℂ) s / l5U (q : ℂ) s L := by
    rw [paramA01_def, h4m2, h2m1]; dsimp only [l5N01, l5U, L]; ring
  have ha02s : paramA02 q m = l5N02 (q : ℂ) s / ((q : ℂ) * L) := by
    rw [paramA02_def, h2m, h2m1]; rfl
  have ha12s : paramA12 q m = l5N12 (q : ℂ) s / ((q : ℂ) ^ 2 * s) := by
    rw [paramA12_def, h2m]; rfl
  have hsum : ∀ k ≠ (0 : Fin 5),
      (∑ i : Fin 5, ∑ j : Fin 5 with i < j,
        firstEigenmatrix A E k i * firstEigenmatrix A E k j * pairRatioSum w i j) +
        (∑ i : Fin 5, firstEigenmatrix A E k i ^ 2) - (Fintype.card X : ℂ) = 0 := by
    intro k hk
    rw [hP, (card_eq_of_firstEigenmatrix hS hE hm hP).1, ← typeIIPoly_apply,
      ← schemeTypeIIPoly_apply]
    rcases fin5_cases' k with rfl | rfl | rfl | rfl | rfl
    · exact (hk rfl).elim
    · rw [schemeTypeIIPoly_one_eq hm, ha01, ha02, ha03, ha04, ha12, ha13, ha14, ha23, ha24,
        ha34, ha01s, ha02s, ha12s]
      exact caseTwo_e1_alg hq0 hs_ne hL_ne hL_eq hrs
    · rw [schemeTypeIIPoly_two_eq hm, ha01, ha02, ha03, ha04, ha12, ha13, ha14, ha23, ha24,
        ha34, ha01s, ha02s, ha12s]
      exact caseTwo_e2_alg hq0 hs_ne hL_ne hL_eq hrs
    · rw [schemeTypeIIPoly_three_eq hm, ha01, ha02, ha04, ha12, ha14, ha24,
        ha01s, ha02s, ha12s]
      exact caseTwo_e3_alg hq0 hs_ne hL_ne hL_eq hrs
    · rw [schemeTypeIIPoly_four_eq hm, ha01, ha02, ha04, ha12, ha14, ha24,
        ha01s, ha02s, ha12s]
      exact caseTwo_e4_alg hq0 hs_ne hL_ne hL_eq hrs
  rw [schemeMatrix_def]
  exact isHadamard_of_typeII_sum_adj_of_norm_eq_one hS hE hnorm hsum

/-- Theorem 1(i): classification when $w_4 = 1$ and $w_1 = 1$. -/
theorem theorem1_i {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {w : Fin 5 → ℂ} (hw₀ : w 0 = 1) (hw_ne : ∀ i, w i ≠ 0) (hw₄ : w 4 = 1) (hw₁ : w 1 = 1) :
    (schemeMatrix w A).IsHadamard ↔
      w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0 ∧ w 3 = 1 := by
  constructor
  · intro hW
    have hx := pairRatioTuple_mem_schemeIdealOne_of_isHadamard hS hE hm hP hw₀ hw₄ hw_ne hW
    have ha₀₁ : pairRatioSum w 0 1 = 2 := by rw [pairRatioSum_apply, hw₀, hw₁]; norm_num
    exact (lemma4_caseOne hq hm hw₀ hw₄ hw_ne hx ha₀₁).2
  · rintro ⟨hw₂, hw₃⟩
    exact isHadamard_of_caseOne hS hE hq hm hP hw₀ hw₄ hw₁ hw₂ hw₃

/-- Theorem 1(ii): classification when $w_4 = 1$ and
`pairRatioSum w 0 1 = paramA01 q m`. -/
theorem theorem1_ii {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {w : Fin 5 → ℂ} (hw₀ : w 0 = 1) (hw_ne : ∀ i, w i ≠ 0) (hw₄ : w 4 = 1)
    (ha₀₁ : pairRatioSum w 0 1 = paramA01 q m) :
    (schemeMatrix w A).IsHadamard ↔ w 2 = paramW2 q m (w 1) ∧ w 3 = 1 := by
  constructor
  · intro hW
    have hx := pairRatioTuple_mem_schemeIdealOne_of_isHadamard hS hE hm hP hw₀ hw₄ hw_ne hW
    exact lemma5_caseTwo hq hm hw₀ hw₄ hw_ne hx ha₀₁
  · rintro ⟨hw₂, hw₃⟩
    have hw₁ : w 1 ^ 2 - paramA01 q m * w 1 + 1 = 0 := by
      rw [pairRatioSum_apply, hw₀, one_div, div_one] at ha₀₁
      have h1 := congr_arg (· * w 1) ha₀₁
      field_simp [hw_ne 1] at h1
      linear_combination h1
    exact isHadamard_of_caseTwo hS hE hq hm hP hw₀ hw₄ hw₁ hw₂ hw₃

/-- Theorem 1: combined classification of complex Hadamard matrices
$W = \sum_{j=0}^4 w_j A_j$ with $w_0 = w_4 = 1$ in Cases (i) and (ii). -/
theorem theorem1 {X : Type*} [Fintype X] [DecidableEq X]
    {A E : Fin 5 → Matrix X X ℂ} (hS : IsSymmAssociationScheme (0 : Fin 5) A)
    (hE : hS.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E)
    {q m : ℕ} (hq : 4 ≤ q) (hm : 2 ≤ m) (hP : firstEigenmatrix A E = sympTraceEigenmatrix q m)
    {w : Fin 5 → ℂ} (hw₀ : w 0 = 1) (hw_ne : ∀ i, w i ≠ 0) (hw₄ : w 4 = 1) :
    (w 1 = 1 → ((schemeMatrix w A).IsHadamard ↔
      w 2 ^ 2 + (2 * ((q : ℂ) ^ (2 * m) - 2) / (q : ℂ) ^ (2 * m)) * w 2 + 1 = 0 ∧
        w 3 = 1)) ∧
    (pairRatioSum w 0 1 = paramA01 q m → ((schemeMatrix w A).IsHadamard ↔
      w 2 = paramW2 q m (w 1) ∧ w 3 = 1)) :=
  ⟨fun hw₁ ↦ theorem1_i hS hE hq hm hP hw₀ hw_ne hw₄ hw₁,
   fun ha₀₁ ↦ theorem1_ii hS hE hq hm hP hw₀ hw_ne hw₄ ha₀₁⟩

end TheoremOne

end Papers.arxiv_1612_00926
