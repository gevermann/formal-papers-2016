module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Subuhi Khan and Mumtaz Riyasat,
"Determinant approach to the 2-Iterated q-Appell and mixed type q-Appell polynomials",
arXiv:1606.04265 (v1), https://arxiv.org/abs/1606.04265.
Original paper copyright (c) 2016 Subuhi Khan and Mumtaz Riyasat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1606_04265.SpecialPolynomials

/-!
# Low-Degree $q$-Special Numbers, Polynomials, and $q = 1 / 2$ Expansions

Low-degree ($n = 1, 2, 3, 4$) closed-form evaluations of the $q$-Bernoulli, $q$-Euler, and
$q$-Genocchi numbers and polynomials over arbitrary fields together with the exact $q = 1 / 2$
expansions of all 2-iterated and mixed-type $q$-Appell polynomials over $\mathbb{R}$ from Section 4
of Subuhi Khan and Mumtaz Riyasat, *"Determinant approach to the 2-Iterated $q$-Appell and mixed
type $q$-Appell polynomials"* (`arXiv:1606.04265v1`).

## Main declarations

* General-$q$ numbers ($n = 1, 2, 3, 4$): closed forms for
  `Papers.«arxiv-1606.04265».qBernoulliNum`, `Papers.«arxiv-1606.04265».qEulerNum`,
  `Papers.«arxiv-1606.04265».qGenocchiEgfNum`, and `Papers.«arxiv-1606.04265».qGenocchiDetNum`,
  plus `Papers.«arxiv-1606.04265».qGenocchiNum_table6_discrepancy_half`.
* General-$q$ polynomials ($n = 1, 2, 3, 4$): monomial expansions for
  `Papers.«arxiv-1606.04265».qBernoulliPoly`, `Papers.«arxiv-1606.04265».qEulerPoly`,
  `Papers.«arxiv-1606.04265».qGenocchiDetPoly`, and `Papers.«arxiv-1606.04265».qGenocchiEgfPoly`,
  plus `Papers.«arxiv-1606.04265».qGenocchiPoly_table7_const_discrepancy_half`.
* Exact $q = 1 / 2$ expansions over `ℝ` ($n = 1, 2, 3, 4$): monomial expansions for all nine
  2-iterated and mixed families, plus
  `Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_table8_discrepancy` and
  `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_table8_discrepancy`.

## Source correspondence

* `2IqAP_Final.tex` (`arXiv:1606.04265v1`):
  - Section 4, Table 6 (lines 876–894): `Papers.«arxiv-1606.04265».qBernoulliNum_one`,
    `Papers.«arxiv-1606.04265».qBernoulliNum_two`, `Papers.«arxiv-1606.04265».qBernoulliNum_three`,
    `Papers.«arxiv-1606.04265».qBernoulliNum_four`, `Papers.«arxiv-1606.04265».qEulerNum_one`,
    `Papers.«arxiv-1606.04265».qEulerNum_two`, `Papers.«arxiv-1606.04265».qEulerNum_three`,
    `Papers.«arxiv-1606.04265».qEulerNum_four`, `Papers.«arxiv-1606.04265».qGenocchiEgfNum_one`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfNum_two`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfNum_three`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfNum_four`,
    `Papers.«arxiv-1606.04265».qGenocchiDetNum_one`,
    `Papers.«arxiv-1606.04265».qGenocchiDetNum_two`,
    `Papers.«arxiv-1606.04265».qGenocchiDetNum_three`,
    `Papers.«arxiv-1606.04265».qGenocchiNum_table6_discrepancy_half`.
  - Section 4, Table 7 (lines 901–924): `Papers.«arxiv-1606.04265».qBernoulliPoly_one`,
    `Papers.«arxiv-1606.04265».qBernoulliPoly_two`,
    `Papers.«arxiv-1606.04265».qBernoulliPoly_three`,
    `Papers.«arxiv-1606.04265».qBernoulliPoly_four`, `Papers.«arxiv-1606.04265».qEulerPoly_one`,
    `Papers.«arxiv-1606.04265».qEulerPoly_two`, `Papers.«arxiv-1606.04265».qEulerPoly_three`,
    `Papers.«arxiv-1606.04265».qEulerPoly_four`,
    `Papers.«arxiv-1606.04265».qGenocchiDetPoly_one`,
    `Papers.«arxiv-1606.04265».qGenocchiDetPoly_two`,
    `Papers.«arxiv-1606.04265».qGenocchiDetPoly_three`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_one`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_two`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_three`,
    `Papers.«arxiv-1606.04265».qGenocchiEgfPoly_four`,
    `Papers.«arxiv-1606.04265».qGenocchiPoly_table7_const_discrepancy_half`.
  - Section 4, Table 8 (lines 931–962):
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_half_one`,
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_half_two`,
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_half_three`,
    `Papers.«arxiv-1606.04265».iteratedQBernoulliPoly_half_four`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_one`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_two`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_three`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_four`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_one`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_two`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_three`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_four`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_half_one`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_half_two`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_half_three`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiDetPoly_half_four`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_half_one`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_half_two`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_half_three`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiDetPoly_half_four`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_half_one`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_half_two`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_half_three`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiDetPoly_half_four`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfPoly_half_two`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfPoly_half_three`,
    `Papers.«arxiv-1606.04265».iteratedQGenocchiEgfPoly_half_four`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_half_one`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_half_two`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_half_three`,
    `Papers.«arxiv-1606.04265».qBernoulliGenocchiEgfPoly_half_four`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_half_one`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_half_two`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_half_three`,
    `Papers.«arxiv-1606.04265».qEulerGenocchiEgfPoly_half_four`,
    `Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_table8_discrepancy`,
    `Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_table8_discrepancy`.

## Formalization notes

* **Section 4, Table 6 (`arXiv:1606.04265v1`, lines 876–894) — $G_{n, q}$ row**: $B_{n, q}$ and
  $E_{n, q}$ match for $n = 0, \dots, 4$, whereas the printed $G_{1, q} = \frac{q}{1 + q}$ ($1 / 3$
  at $q = 1 / 2 \in (0, 1)$) differs from both
  `Papers.«arxiv-1606.04265».qGenocchiDetNum (1 / 2 : ℝ) 1 = -1 / 3`
  and `Papers.«arxiv-1606.04265».qGenocchiEgfNum (1 / 2 : ℝ) 1 = 1`
  (`Papers.«arxiv-1606.04265».qGenocchiNum_table6_discrepancy_half`).
* **Section 4, Table 7 (`arXiv:1606.04265v1`, lines 901–924) — $G_{n, q}(x)$ row**: $B_{n, q}(x)$
  and $E_{n, q}(x)$ match verbatim for $n = 1, 2, 3, 4$, while $G_{3, q}(x)$ prints constant term
  $\frac{2 q^3 + q^2}{1 + q}$ ($1 / 3$ at $q = 1 / 2$) instead of Table 6's
  $\frac{2 q^3 + q^2}{(1 + q)^2}$ ($2 / 9$ at $q = 1 / 2$)
  (`Papers.«arxiv-1606.04265».qGenocchiPoly_table7_const_discrepancy_half`).
* **Section 4, Table 8 (`arXiv:1606.04265v1`, lines 931–962) — arithmetic comparisons at
  $q = 1 / 2$**: $B_{n, 1/2}^{[2]}(x)$ matches verbatim for $n = 1, 2, 3, 4$. In
  $E_{n, 1/2}^{[2]}(x)$, $n = 2$ has constant term $1 / 8$ (printed $-1 / 16$) and $n = 4$ has
  linear coefficient $75 / 128$ (printed $125 / 1024$)
  (`Papers.«arxiv-1606.04265».iteratedQEulerPoly_half_table8_discrepancy`). In ${}_B E_{n, 1/2}(x)$,
  $n = 2$ has linear and constant terms $-7 / 4$ and $79 / 168$ (printed $-3 / 2$ and $51 / 168$)
  and $n = 4$ has quadratic and linear terms $395 / 384$ and $379 / 1536$ (printed $-445 / 384$ and
  $-461 / 1536$) (`Papers.«arxiv-1606.04265».qBernoulliEulerPoly_half_table8_discrepancy`). Exact
  $q = 1 / 2$ expansions for the $q$-Genocchi families are given under both conventions.
-/

@[expose] public section

namespace Papers.arxiv_1606_04265

open Finset Polynomial Matrix QCalculus
open scoped Polynomial

section LowDegreeHelpers

private lemma poly_eq_of_deg_le_four {R : Type*} [Semiring R] {p q : R[X]}
    (hp : ∀ m ≥ 5, p.coeff m = 0) (hq : ∀ m ≥ 5, q.coeff m = 0)
    (h0 : p.coeff 0 = q.coeff 0) (h1 : p.coeff 1 = q.coeff 1)
    (h2 : p.coeff 2 = q.coeff 2) (h3 : p.coeff 3 = q.coeff 3)
    (h4 : p.coeff 4 = q.coeff 4) : p = q := by
  ext m; rcases lt_or_ge m 5 with hm | hm
  · interval_cases m <;> assumption
  · rw [hp m hm, hq m hm]

section CommRingHelpers

variable {R : Type*} [CommRing R]

private lemma qInt_two_eq (q : R) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
private lemma qInt_three_eq (q : R) : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by
  rw [QAnalogue.qInt_succ, qInt_two_eq]
private lemma qInt_four_eq (q : R) : QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 := by
  rw [QAnalogue.qInt_succ, qInt_three_eq]
private lemma qInt_five_eq (q : R) : QAnalogue.qInt q 5 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [QAnalogue.qInt_succ, qInt_four_eq]
private lemma qFactorial_three_eq (q : R) :
    QAnalogue.qFactorial q 3 = QAnalogue.qInt q 2 * QAnalogue.qInt q 3 := by
  rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right, one_mul]
private lemma qBinom_three_two_eq (q : R) : QAnalogue.qBinom q 3 2 = QAnalogue.qInt q 3 := by
  simpa using (QAnalogue.qBinom_sub_self q (n := 3) (k := 1) (by omega))
private lemma qBinom_four_two_eq (q : R) :
    QAnalogue.qBinom q 4 2 = (1 + q ^ 2) * QAnalogue.qInt q 3 := by
  rw [QAnalogue.qBinom_succ_succ, qBinom_three_two_eq, QAnalogue.qBinom_one_right]; ring
private lemma qBinom_four_three_eq (q : R) : QAnalogue.qBinom q 4 3 = QAnalogue.qInt q 4 := by
  simpa using (QAnalogue.qBinom_sub_self q (n := 4) (k := 1) (by omega))
private lemma sum_Icc_one_two (f : ℕ → R) : ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
private lemma sum_Icc_one_three (f : ℕ → R) : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_two]
private lemma sum_Icc_one_four (f : ℕ → R) :
    ∑ k ∈ Finset.Icc 1 4, f k = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_three]
private lemma qReciprocalSeq_two_eq (q : R) (a : ℕ → R) :
    qReciprocalSeq q a 1 2 = -(QAnalogue.qInt q 2 * a 1 * qReciprocalSeq q a 1 1 + a 2) := by
  rw [qReciprocalSeq_succ, sum_Icc_one_two, QAnalogue.qBinom_one_right, QAnalogue.qBinom_self,
    qReciprocalSeq_zero]; ring
private lemma qReciprocalSeq_three_eq (q : R) (a : ℕ → R) :
    qReciprocalSeq q a 1 3 = -(QAnalogue.qInt q 3 * a 1 * qReciprocalSeq q a 1 2 +
      QAnalogue.qInt q 3 * a 2 * qReciprocalSeq q a 1 1 + a 3) := by
  rw [qReciprocalSeq_succ, sum_Icc_one_three, QAnalogue.qBinom_one_right, qBinom_three_two_eq,
    QAnalogue.qBinom_self, qReciprocalSeq_zero]; ring
private lemma qReciprocalSeq_four_eq (q : R) (a : ℕ → R) :
    qReciprocalSeq q a 1 4 = -(QAnalogue.qInt q 4 * a 1 * qReciprocalSeq q a 1 3 +
      (1 + q ^ 2) * QAnalogue.qInt q 3 * a 2 * qReciprocalSeq q a 1 2 +
      QAnalogue.qInt q 4 * a 3 * qReciprocalSeq q a 1 1 + a 4) := by
  rw [qReciprocalSeq_succ, sum_Icc_one_four, QAnalogue.qBinom_one_right, qBinom_four_two_eq,
    qBinom_four_three_eq, QAnalogue.qBinom_self, qReciprocalSeq_zero]; ring

private lemma coeff_deg4_vals (c4 c3 c2 c1 c0 : R) :
    (∀ m ≥ 5, (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff m = 0) ∧
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 0 = c0 ∧
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 1 = c1 ∧
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 2 = c2 ∧
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 3 = c3 ∧
      (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 4 = c4 := by
  refine ⟨fun m hm ↦ ?_, by simp, by simp, by simp, by simp, by simp⟩
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≠ m := by omega
  have hm2 : m ≠ 2 := by omega
  have hm3 : m ≠ 3 := by omega
  have hm4 : m ≠ 4 := by omega
  simp [coeff_C, coeff_X, hm0, hm1, hm2, hm3, hm4]

private lemma qAppellSeq_eq_deg4 (q : R) (a : ℕ → R) (n : ℕ) (hn : n ≤ 4) (c4 c3 c2 c1 c0 : R)
    (h0 : (qAppellSeq q a n).coeff 0 = c0) (h1 : (qAppellSeq q a n).coeff 1 = c1)
    (h2 : (qAppellSeq q a n).coeff 2 = c2) (h3 : (qAppellSeq q a n).coeff 3 = c3)
    (h4 : (qAppellSeq q a n).coeff 4 = c4) :
    qAppellSeq q a n = C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 := by
  obtain ⟨hq5, hq0, hq1, hq2, hq3, hq4⟩ := coeff_deg4_vals c4 c3 c2 c1 c0
  exact poly_eq_of_deg_le_four (fun m hm ↦ by rw [coeff_qAppellSeq, ite_eq_right (by omega)]) hq5
    (h0.trans hq0.symm) (h1.trans hq1.symm) (h2.trans hq2.symm) (h3.trans hq3.symm)
    (h4.trans hq4.symm)

private lemma qAppellSeq_one_eq (q : R) (a : ℕ → R) :
    qAppellSeq q a 1 = C (a 0) * X + C (a 1) := by
  simpa using qAppellSeq_eq_deg4 q a 1 (by omega) 0 0 0 (a 0) (a 1)
    (by simp) (by simp) (by simp) (by simp) (by simp)
private lemma qAppellSeq_two_eq (q : R) (a : ℕ → R) :
    qAppellSeq q a 2 = C (a 0) * X ^ 2 + C (QAnalogue.qInt q 2 * a 1) * X + C (a 2) := by
  simpa [add_assoc] using qAppellSeq_eq_deg4 q a 2 (by omega) 0 0 (a 0)
    (QAnalogue.qInt q 2 * a 1) (a 2) (by simp) (by simp) (by simp) (by simp) (by simp)
private lemma qAppellSeq_three_eq (q : R) (a : ℕ → R) :
    qAppellSeq q a 3 = C (a 0) * X ^ 3 + C (QAnalogue.qInt q 3 * a 1) * X ^ 2 +
      C (QAnalogue.qInt q 3 * a 2) * X + C (a 3) := by
  simpa [add_assoc] using qAppellSeq_eq_deg4 q a 3 (by omega) 0 (a 0) (QAnalogue.qInt q 3 * a 1)
    (QAnalogue.qInt q 3 * a 2) (a 3) (by simp) (by simp) (by simp [qBinom_three_two_eq]) (by simp)
    (by simp)
private lemma qAppellSeq_four_eq (q : R) (a : ℕ → R) :
    qAppellSeq q a 4 = C (a 0) * X ^ 4 + C (QAnalogue.qInt q 4 * a 1) * X ^ 3 +
      C ((1 + q ^ 2) * QAnalogue.qInt q 3 * a 2) * X ^ 2 +
      C (QAnalogue.qInt q 4 * a 3) * X + C (a 4) :=
  qAppellSeq_eq_deg4 q a 4 (by omega) (a 0) (QAnalogue.qInt q 4 * a 1)
    ((1 + q ^ 2) * QAnalogue.qInt q 3 * a 2) (QAnalogue.qInt q 4 * a 3) (a 4) (by simp) (by simp)
    (by simp [qBinom_four_two_eq]) (by simp [qBinom_four_three_eq]) (by simp)

end CommRingHelpers

section FieldHelpers

variable {K : Type*} [Field K]

private lemma four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
private lemma eight_ne_zero (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  rw [show (8 : K) = 4 * 2 by norm_num]; exact mul_ne_zero (four_ne_zero h2) h2
private lemma sixteen_ne_zero (h2 : (2 : K) ≠ 0) : (16 : K) ≠ 0 := by
  rw [show (16 : K) = 8 * 2 by norm_num]; exact mul_ne_zero (eight_ne_zero h2) h2
private lemma qBernoulliRecip_vals (q : K) :
    qBernoulliRecipSeq q 1 = 1 / QAnalogue.qInt q 2 ∧
      qBernoulliRecipSeq q 2 = 1 / QAnalogue.qInt q 3 ∧
      qBernoulliRecipSeq q 3 = 1 / QAnalogue.qInt q 4 ∧
      qBernoulliRecipSeq q 4 = 1 / QAnalogue.qInt q 5 := ⟨rfl, rfl, rfl, rfl⟩
private lemma qGenocchiDetRecip_vals (q : K) :
    qGenocchiDetRecipSeq q 1 = 1 / (2 * QAnalogue.qInt q 2) ∧
      qGenocchiDetRecipSeq q 2 = 1 / (2 * QAnalogue.qInt q 3) ∧
      qGenocchiDetRecipSeq q 3 = 1 / (2 * QAnalogue.qInt q 4) ∧
      qGenocchiDetRecipSeq q 4 = 1 / (2 * QAnalogue.qInt q 5) := ⟨rfl, rfl, rfl, rfl⟩

end FieldHelpers

end LowDegreeHelpers

/-! ### General-$q$ closed-form numbers ($n = 1, 2, 3, 4$) -/

section LowDegreeNumbers

variable {K : Type*} [Field K]

/-- Closed-form evaluation $B_{1, q} = -(1 + q)^{-1}$ over a field `K` when $1 + q \ne 0$. -/
theorem qBernoulliNum_one {q : K} (hq : 1 + q ≠ 0) : qBernoulliNum q 1 = -(1 + q)⁻¹ := by
  have hconv := congrFun (qBinomConv_recip_qBernoulliNum q) 1
  rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_one, qDeltaSeq_succ,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qBernoulliRecipSeq_zero,
    (qBernoulliRecip_vals q).1, qInt_two_eq, qBernoulliNum_zero] at hconv
  apply mul_left_cancel₀ hq
  have h1 : (1 + q) * (1 * 1 * qBernoulliNum q 1 + 1 * (1 / (1 + q)) * 1) = 0 := by
    rw [hconv, mul_zero]
  rw [← one_div]; field_simp [hq] at h1 ⊢; exact eq_neg_of_add_eq_zero_left h1
/-- Closed-form evaluation $B_{2, q} = \frac{q^2}{[3]_q!}$ over `K` when $[2]_q, [3]_q \ne 0$. -/
theorem qBernoulliNum_two {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0) :
    qBernoulliNum q 2 = q ^ 2 / QAnalogue.qFactorial q 3 := by
  have h1q : 1 + q ≠ 0 := by rwa [← qInt_two_eq]
  obtain ⟨hr1, hr2, _, _⟩ := qBernoulliRecip_vals q
  have hb1 := qBernoulliNum_one h1q; rw [qBernoulliNum_def] at hb1 ⊢
  rw [qReciprocalSeq_two_eq, hb1, hr1, hr2, qFactorial_three_eq]
  field_simp [hq2, hq3, h1q]; rw [qInt_two_eq, qInt_three_eq]; ring
/-- Closed-form $B_{3, q} = \frac{(1 - q) q^3}{[2]_q [4]_q}$ when $[2]_q, [3]_q, [4]_q \ne 0$. -/
theorem qBernoulliNum_three {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0)
    (hq4 : QAnalogue.qInt q 4 ≠ 0) :
    qBernoulliNum q 3 = (1 - q) * q ^ 3 / (QAnalogue.qInt q 2 * QAnalogue.qInt q 4) := by
  have h1q : 1 + q ≠ 0 := by rwa [← qInt_two_eq]
  obtain ⟨hr1, hr2, hr3, _⟩ := qBernoulliRecip_vals q
  have hb1 := qBernoulliNum_one h1q; have hb2 := qBernoulliNum_two hq2 hq3
  rw [qBernoulliNum_def] at hb1 hb2 ⊢
  rw [qReciprocalSeq_three_eq, hb1, hb2, hr1, hr2, hr3, qFactorial_three_eq]
  field_simp [hq2, hq3, hq4, h1q]; rw [qInt_two_eq, qInt_four_eq]; ring
/-- Closed-form evaluation $B_{4, q} = \frac{q^4 (1 - q^2 - 2 q^3 - q^4 + q^6)}{[2]_q^2 [3]_q
[5]_q}$ over `K` when $[2]_q, [3]_q, [4]_q, [5]_q \ne 0$. -/
theorem qBernoulliNum_four {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0)
    (hq4 : QAnalogue.qInt q 4 ≠ 0) (hq5 : QAnalogue.qInt q 5 ≠ 0) :
    qBernoulliNum q 4 = q ^ 4 * (1 - q ^ 2 - 2 * q ^ 3 - q ^ 4 + q ^ 6) /
      (QAnalogue.qInt q 2 ^ 2 * QAnalogue.qInt q 3 * QAnalogue.qInt q 5) := by
  have h1q : 1 + q ≠ 0 := by rwa [← qInt_two_eq]
  obtain ⟨hr1, hr2, hr3, hr4⟩ := qBernoulliRecip_vals q
  have hb1 := qBernoulliNum_one h1q; have hb2 := qBernoulliNum_two hq2 hq3
  have hb3 := qBernoulliNum_three hq2 hq3 hq4; rw [qBernoulliNum_def] at hb1 hb2 hb3 ⊢
  rw [qReciprocalSeq_four_eq, hb1, hb2, hb3, hr1, hr2, hr3, hr4, qFactorial_three_eq]
  field_simp [hq2, hq3, hq4, hq5, h1q]; rw [qInt_two_eq, qInt_three_eq, qInt_five_eq]; ring

/-- Closed-form evaluation $E_{1, q} = -\frac{1}{2}$ over `K` when $2 \ne 0$. -/
theorem qEulerNum_one (q : K) (h2 : (2 : K) ≠ 0) : qEulerNum q 1 = -(1 / 2) := by
  have hconv := congrFun (qBinomConv_recip_qEulerNum q) 1
  rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_one, qDeltaSeq_succ,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qEulerRecipSeq_zero,
    qEulerRecipSeq_succ, qEulerNum_zero] at hconv
  apply mul_left_cancel₀ h2
  have h1 : (2 : K) * (1 * 1 * qEulerNum q 1 + 1 * (1 / 2) * 1) = 0 := by rw [hconv, mul_zero]
  field_simp [h2] at h1 ⊢; exact eq_neg_of_add_eq_zero_left h1
/-- Closed-form evaluation $E_{2, q} = \frac{1}{4} (-1 + q)$ over `K` when $2 \ne 0$. -/
theorem qEulerNum_two (q : K) (h2 : (2 : K) ≠ 0) : qEulerNum q 2 = (1 / 4) * (-1 + q) := by
  have he1 := qEulerNum_one q h2; rw [qEulerNum_def] at he1 ⊢
  rw [qReciprocalSeq_two_eq, he1, qEulerRecipSeq_succ, qEulerRecipSeq_succ]
  field_simp [h2, four_ne_zero h2]; rw [qInt_two_eq]; ring
/-- Closed-form $E_{3, q} = \frac{1}{8} (-1 + 2 q + 2 q^2 - q^3)$ over `K` when $2 \ne 0$. -/
theorem qEulerNum_three (q : K) (h2 : (2 : K) ≠ 0) :
    qEulerNum q 3 = (1 / 8) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3) := by
  have he1 := qEulerNum_one q h2; have he2 := qEulerNum_two q h2; rw [qEulerNum_def] at he1 he2 ⊢
  rw [qReciprocalSeq_three_eq, he1, he2, qEulerRecipSeq_succ, qEulerRecipSeq_succ,
    qEulerRecipSeq_succ]
  field_simp [h2, four_ne_zero h2, eight_ne_zero h2]; rw [qInt_three_eq]; ring
/-- Closed-form $E_{4, q} = \frac{1}{16} (q - 1) [3]_q! (q^2 - 4 q + 1)$ over `K` ($2 \ne 0$). -/
theorem qEulerNum_four (q : K) (h2 : (2 : K) ≠ 0) :
    qEulerNum q 4 = (1 / 16) * (q - 1) * QAnalogue.qFactorial q 3 * (q ^ 2 - 4 * q + 1) := by
  have he1 := qEulerNum_one q h2; have he2 := qEulerNum_two q h2; have he3 := qEulerNum_three q h2
  rw [qEulerNum_def] at he1 he2 he3 ⊢
  rw [qReciprocalSeq_four_eq, he1, he2, he3, qEulerRecipSeq_succ, qEulerRecipSeq_succ,
    qEulerRecipSeq_succ, qEulerRecipSeq_succ, qFactorial_three_eq]
  field_simp [h2, four_ne_zero h2, eight_ne_zero h2, sixteen_ne_zero h2]
  rw [qInt_two_eq, qInt_three_eq, qInt_four_eq]; ring

/-- Closed-form evaluation $G_{1, q} = 1$ of the first generating-function $q$-Genocchi number. -/
theorem qGenocchiEgfNum_one (q : K) : qGenocchiEgfNum q 1 = 1 := by simp [qGenocchiEgfNum_succ]
/-- Closed-form $G_{2, q} = -\frac{[2]_q}{2}$ (generating-function convention) when $2 \ne 0$. -/
theorem qGenocchiEgfNum_two (q : K) (h2 : (2 : K) ≠ 0) :
    qGenocchiEgfNum q 2 = -(QAnalogue.qInt q 2 / 2) := by
  rw [qGenocchiEgfNum_succ, qEulerNum_one q h2]; ring
/-- Closed-form $G_{3, q} = \frac{[3]_q}{4} (-1 + q)$ (generating-function) when $2 \ne 0$. -/
theorem qGenocchiEgfNum_three (q : K) (h2 : (2 : K) ≠ 0) :
    qGenocchiEgfNum q 3 = (QAnalogue.qInt q 3 / 4) * (-1 + q) := by
  rw [qGenocchiEgfNum_succ, qEulerNum_two q h2]; ring
/-- Closed-form $G_{4, q} = \frac{[4]_q}{8} (-1 + 2 q + 2 q^2 - q^3)$ (generating-function,
$2 \ne 0$). -/
theorem qGenocchiEgfNum_four (q : K) (h2 : (2 : K) ≠ 0) :
    qGenocchiEgfNum q 4 = (QAnalogue.qInt q 4 / 8) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3) := by
  rw [qGenocchiEgfNum_succ, qEulerNum_three q h2]; ring

/-- Closed-form $G_{1, q} = -\frac{1}{2 [2]_q}$ (determinant convention) when $2, [2]_q \ne 0$. -/
theorem qGenocchiDetNum_one {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0) :
    qGenocchiDetNum q 1 = -(1 / (2 * QAnalogue.qInt q 2)) := by
  have hconv := congrFun (qBinomConv_recip_qGenocchiDetNum q) 1
  rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_one, qDeltaSeq_succ,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, qGenocchiDetRecipSeq_zero,
    (qGenocchiDetRecip_vals q).1, qGenocchiDetNum_zero] at hconv
  apply mul_left_cancel₀ (mul_ne_zero h2 hq2)
  have h1 : 2 * QAnalogue.qInt q 2 *
      (1 * 1 * qGenocchiDetNum q 1 + 1 * (1 / (2 * QAnalogue.qInt q 2)) * 1) = 0 := by
    rw [hconv, mul_zero]
  field_simp [h2, hq2] at h1 ⊢; exact eq_neg_of_add_eq_zero_left h1

/-- Closed-form $G_{2, q} = \frac{-1 - q + q^2}{4 [3]_q!}$ (determinant) when $2, [2]_q, [3]_q \ne
0$. -/
theorem qGenocchiDetNum_two {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0)
    (hq3 : QAnalogue.qInt q 3 ≠ 0) :
    qGenocchiDetNum q 2 = (-1 - q + q ^ 2) / (4 * QAnalogue.qFactorial q 3) := by
  obtain ⟨hr1, hr2, _, _⟩ := qGenocchiDetRecip_vals q
  have hg1 := qGenocchiDetNum_one h2 hq2; rw [qGenocchiDetNum_def] at hg1 ⊢
  rw [qReciprocalSeq_two_eq, hg1, hr1, hr2, qFactorial_three_eq]
  field_simp [h2, four_ne_zero h2, hq2, hq3]; rw [qInt_two_eq, qInt_three_eq]; ring

/-- Closed-form $G_{3, q} = \frac{-1 - q + 2 q^2 + 3 q^3 - q^4}{8 [2]_q [4]_q}$ (determinant) when
$2, [2]_q, [3]_q, [4]_q \ne 0$. -/
theorem qGenocchiDetNum_three {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0)
    (hq3 : QAnalogue.qInt q 3 ≠ 0) (hq4 : QAnalogue.qInt q 4 ≠ 0) :
    qGenocchiDetNum q 3 =
      (-1 - q + 2 * q ^ 2 + 3 * q ^ 3 - q ^ 4) / (8 * QAnalogue.qInt q 2 * QAnalogue.qInt q 4) := by
  obtain ⟨hr1, hr2, hr3, _⟩ := qGenocchiDetRecip_vals q
  have hg1 := qGenocchiDetNum_one h2 hq2; have hg2 := qGenocchiDetNum_two h2 hq2 hq3
  rw [qGenocchiDetNum_def] at hg1 hg2 ⊢
  rw [qReciprocalSeq_three_eq, hg1, hg2, hr1, hr2, hr3, qFactorial_three_eq]
  field_simp [h2, four_ne_zero h2, eight_ne_zero h2, hq2, hq3, hq4]
  rw [qInt_two_eq, qInt_four_eq]; ring

end LowDegreeNumbers

/-! ### General-$q$ closed-form polynomials ($n = 1, 2, 3, 4$) -/

section LowDegreePolynomials

variable {K : Type*} [Field K]

/-- Monomial expansion $B_{1, q}(x) = x - \frac{1}{1 + q}$ in `K[X]` when $1 + q \ne 0$. -/
theorem qBernoulliPoly_one {q : K} (hq : 1 + q ≠ 0) :
    qBernoulliPoly q 1 = X - C (1 / (1 + q)) := by
  rw [qBernoulliPoly_def, qAppellSeq_one_eq, qBernoulliNum_zero, qBernoulliNum_one hq,
    one_div, map_one, map_neg]; ring
/-- Monomial expansion $B_{2, q}(x) = x^2 - \frac{[2]_q}{1 + q} x + \frac{q^2}{[3]_q [2]_q}$ in
`K[X]` when $[2]_q, [3]_q \ne 0$. -/
theorem qBernoulliPoly_two {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0) :
    qBernoulliPoly q 2 = X ^ 2 - C (QAnalogue.qInt q 2 / (1 + q)) * X +
      C (q ^ 2 / (QAnalogue.qInt q 3 * QAnalogue.qInt q 2)) := by
  have h1q : 1 + q ≠ 0 := by rwa [← qInt_two_eq]
  rw [qBernoulliPoly_def, qAppellSeq_two_eq, qBernoulliNum_zero, qBernoulliNum_one h1q,
    qBernoulliNum_two hq2 hq3, qFactorial_three_eq, mul_comm (QAnalogue.qInt q 2)
      (QAnalogue.qInt q 3), show QAnalogue.qInt q 2 * -(1 + q)⁻¹ = -(QAnalogue.qInt q 2 / (1 + q))
      by ring, map_one, map_neg]; ring
/-- Monomial expansion $B_{3, q}(x) = x^3 - \frac{[3]_q}{1 + q} x^2 + \frac{q^2}{[2]_q} x +
\frac{(1 - q) q^3}{[2]_q [4]_q}$ in `K[X]` when $[2]_q, [3]_q, [4]_q \ne 0$. -/
theorem qBernoulliPoly_three {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0)
    (hq4 : QAnalogue.qInt q 4 ≠ 0) :
    qBernoulliPoly q 3 = X ^ 3 - C (QAnalogue.qInt q 3 / (1 + q)) * X ^ 2 +
      C (q ^ 2 / QAnalogue.qInt q 2) * X +
      C ((1 - q) * q ^ 3 / (QAnalogue.qInt q 2 * QAnalogue.qInt q 4)) := by
  have h1q : 1 + q ≠ 0 := by rwa [← qInt_two_eq]
  have hc1 : QAnalogue.qInt q 3 * (q ^ 2 / QAnalogue.qFactorial q 3) =
      q ^ 2 / QAnalogue.qInt q 2 := by rw [qFactorial_three_eq]; field_simp [hq2, hq3]
  rw [qBernoulliPoly_def, qAppellSeq_three_eq, qBernoulliNum_zero, qBernoulliNum_one h1q,
    qBernoulliNum_two hq2 hq3, qBernoulliNum_three hq2 hq3 hq4, hc1,
    show QAnalogue.qInt q 3 * -(1 + q)⁻¹ = -(QAnalogue.qInt q 3 / (1 + q)) by ring,
    map_one, map_neg]; ring
/-- Monomial expansion $B_{4, q}(x) = x^4 - \frac{[4]_q}{1 + q} x^3 + \frac{[4]_q q^2}{[2]_q^2} x^2
+ \frac{(1 - q) q^3}{[2]_q} x + B_{4, q}$ in `K[X]` when $[2]_q, [3]_q, [4]_q, [5]_q \ne 0$. -/
theorem qBernoulliPoly_four {q : K} (hq2 : QAnalogue.qInt q 2 ≠ 0) (hq3 : QAnalogue.qInt q 3 ≠ 0)
    (hq4 : QAnalogue.qInt q 4 ≠ 0) (hq5 : QAnalogue.qInt q 5 ≠ 0) :
    qBernoulliPoly q 4 = X ^ 4 - C (QAnalogue.qInt q 4 / (1 + q)) * X ^ 3 +
      C (QAnalogue.qInt q 4 * q ^ 2 / QAnalogue.qInt q 2 ^ 2) * X ^ 2 +
      C ((1 - q) * q ^ 3 / QAnalogue.qInt q 2) * X +
      C (q ^ 4 * (1 - q ^ 2 - 2 * q ^ 3 - q ^ 4 + q ^ 6) /
        (QAnalogue.qInt q 2 ^ 2 * QAnalogue.qInt q 3 * QAnalogue.qInt q 5)) := by
  have h1q : 1 + q ≠ 0 := by rwa [← qInt_two_eq]
  have hc2 : (1 + q ^ 2) * QAnalogue.qInt q 3 * (q ^ 2 / QAnalogue.qFactorial q 3) =
      QAnalogue.qInt q 4 * q ^ 2 / QAnalogue.qInt q 2 ^ 2 := by
    rw [qFactorial_three_eq]; field_simp [hq2, hq3]; rw [qInt_two_eq, qInt_four_eq]; ring
  have hc1 : QAnalogue.qInt q 4 * ((1 - q) * q ^ 3 / (QAnalogue.qInt q 2 * QAnalogue.qInt q 4)) =
      (1 - q) * q ^ 3 / QAnalogue.qInt q 2 := by field_simp [hq2, hq4]
  rw [qBernoulliPoly_def, qAppellSeq_four_eq, qBernoulliNum_zero, qBernoulliNum_one h1q,
    qBernoulliNum_two hq2 hq3, qBernoulliNum_three hq2 hq3 hq4,
    qBernoulliNum_four hq2 hq3 hq4 hq5, hc2, hc1,
    show QAnalogue.qInt q 4 * -(1 + q)⁻¹ = -(QAnalogue.qInt q 4 / (1 + q)) by ring,
    map_one, map_neg]; ring

/-- Monomial expansion $E_{1, q}(x) = x - \frac{1}{2}$ in `K[X]` when $2 \ne 0$. -/
theorem qEulerPoly_one (q : K) (h2 : (2 : K) ≠ 0) : qEulerPoly q 1 = X - C (1 / 2) := by
  rw [qEulerPoly_def, qAppellSeq_one_eq, qEulerNum_zero, qEulerNum_one q h2, map_one, map_neg]; ring
/-- Monomial expansion $E_{2, q}(x) = x^2 - \frac{[2]_q}{2} x + \frac{1}{4}(-1 + q)$ ($2 \ne 0$). -/
theorem qEulerPoly_two (q : K) (h2 : (2 : K) ≠ 0) :
    qEulerPoly q 2 = X ^ 2 - C (QAnalogue.qInt q 2 / 2) * X + C ((1 / 4) * (-1 + q)) := by
  rw [qEulerPoly_def, qAppellSeq_two_eq, qEulerNum_zero, qEulerNum_one q h2, qEulerNum_two q h2,
    show QAnalogue.qInt q 2 * -(1 / 2 : K) = -(QAnalogue.qInt q 2 / 2) by ring, map_one, map_neg]
  ring
/-- Monomial expansion $E_{3, q}(x) = x^3 - \frac{[3]_q}{2} x^2 + \frac{[3]_q}{4}(-1 + q) x +
\frac{1}{8}(-1 + 2 q + 2 q^2 - q^3)$ in `K[X]` when $2 \ne 0$. -/
theorem qEulerPoly_three (q : K) (h2 : (2 : K) ≠ 0) :
    qEulerPoly q 3 = X ^ 3 - C (QAnalogue.qInt q 3 / 2) * X ^ 2 +
      C ((QAnalogue.qInt q 3 / 4) * (-1 + q)) * X +
      C ((1 / 8) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3)) := by
  rw [qEulerPoly_def, qAppellSeq_three_eq, qEulerNum_zero, qEulerNum_one q h2, qEulerNum_two q h2,
    qEulerNum_three q h2,
    show QAnalogue.qInt q 3 * -(1 / 2 : K) = -(QAnalogue.qInt q 3 / 2) by ring,
    show QAnalogue.qInt q 3 * ((1 / 4 : K) * (-1 + q)) = (QAnalogue.qInt q 3 / 4) * (-1 + q)
      by ring, map_one, map_neg]; ring
/-- Monomial expansion $E_{4, q}(x) = x^4 - \frac{[4]_q}{2} x^3 +
\frac{[4]_q [3]_q (q - 1)}{4 [2]_q} x^2 + \frac{[4]_q (-1 + 2 q + 2 q^2 - q^3)}{8} x + E_{4, q}$ in
`K[X]` when $2 \ne 0$ and $[2]_q \ne 0$. -/
theorem qEulerPoly_four {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0) :
    qEulerPoly q 4 = X ^ 4 - C (QAnalogue.qInt q 4 / 2) * X ^ 3 +
      C (QAnalogue.qInt q 4 * QAnalogue.qInt q 3 * (q - 1) / (4 * QAnalogue.qInt q 2)) * X ^ 2 +
      C (QAnalogue.qInt q 4 * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3) / 8) * X +
      C ((q - 1) * QAnalogue.qFactorial q 3 * (q ^ 2 - 4 * q + 1) / 16) := by
  have hc2 : (1 + q ^ 2) * QAnalogue.qInt q 3 * ((1 / 4) * (-1 + q)) =
      QAnalogue.qInt q 4 * QAnalogue.qInt q 3 * (q - 1) / (4 * QAnalogue.qInt q 2) := by
    field_simp [four_ne_zero h2, hq2]; rw [qInt_two_eq, qInt_four_eq]; ring
  rw [qEulerPoly_def, qAppellSeq_four_eq, qEulerNum_zero, qEulerNum_one q h2, qEulerNum_two q h2,
    qEulerNum_three q h2, qEulerNum_four q h2, hc2,
    show QAnalogue.qInt q 4 * -(1 / 2 : K) = -(QAnalogue.qInt q 4 / 2) by ring,
    show QAnalogue.qInt q 4 * ((1 / 8 : K) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3)) =
      QAnalogue.qInt q 4 * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3) / 8 by ring,
    show (1 / 16 : K) * (q - 1) * QAnalogue.qFactorial q 3 * (q ^ 2 - 4 * q + 1) =
      (q - 1) * QAnalogue.qFactorial q 3 * (q ^ 2 - 4 * q + 1) / 16 by ring,
    map_one, map_neg]; ring

/-- Monomial expansion $G_{1, q}(x) = x - \frac{1}{2 [2]_q}$ (determinant) when $2, [2]_q \ne 0$. -/
theorem qGenocchiDetPoly_one {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0) :
    qGenocchiDetPoly q 1 = X - C (1 / (2 * QAnalogue.qInt q 2)) := by
  rw [qGenocchiDetPoly_def, qAppellSeq_one_eq, qGenocchiDetNum_zero,
    qGenocchiDetNum_one h2 hq2, map_one, map_neg]; ring
/-- Monomial expansion $G_{2, q}(x) = x^2 - \frac{1}{2} x + \frac{-1 - q + q^2}{4 [3]_q!}$
(determinant convention) when $2, [2]_q, [3]_q \ne 0$. -/
theorem qGenocchiDetPoly_two {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0)
    (hq3 : QAnalogue.qInt q 3 ≠ 0) :
    qGenocchiDetPoly q 2 =
      X ^ 2 - C (1 / 2) * X + C ((-1 - q + q ^ 2) / (4 * QAnalogue.qFactorial q 3)) := by
  have hc1 : QAnalogue.qInt q 2 * -(1 / (2 * QAnalogue.qInt q 2)) = -(1 / 2) := by
    field_simp [h2, hq2]
  rw [qGenocchiDetPoly_def, qAppellSeq_two_eq, qGenocchiDetNum_zero,
    qGenocchiDetNum_one h2 hq2, qGenocchiDetNum_two h2 hq2 hq3, hc1, map_one, map_neg]; ring
/-- Monomial expansion $G_{3, q}(x) = x^3 - \frac{[3]_q}{2 [2]_q} x^2 +
\frac{-1 - q + q^2}{4 [2]_q} x + G_{3, q}$ (determinant) when $2, [2]_q, [3]_q, [4]_q \ne 0$. -/
theorem qGenocchiDetPoly_three {q : K} (h2 : (2 : K) ≠ 0) (hq2 : QAnalogue.qInt q 2 ≠ 0)
    (hq3 : QAnalogue.qInt q 3 ≠ 0) (hq4 : QAnalogue.qInt q 4 ≠ 0) :
    qGenocchiDetPoly q 3 = X ^ 3 - C (QAnalogue.qInt q 3 / (2 * QAnalogue.qInt q 2)) * X ^ 2 +
      C ((-1 - q + q ^ 2) / (4 * QAnalogue.qInt q 2)) * X +
      C ((-1 - q + 2 * q ^ 2 + 3 * q ^ 3 - q ^ 4) /
        (8 * QAnalogue.qInt q 2 * QAnalogue.qInt q 4)) := by
  have hc1 : QAnalogue.qInt q 3 * ((-1 - q + q ^ 2) / (4 * QAnalogue.qFactorial q 3)) =
      (-1 - q + q ^ 2) / (4 * QAnalogue.qInt q 2) := by
    rw [qFactorial_three_eq]; field_simp [four_ne_zero h2, hq2, hq3]
  rw [qGenocchiDetPoly_def, qAppellSeq_three_eq, qGenocchiDetNum_zero,
    qGenocchiDetNum_one h2 hq2, qGenocchiDetNum_two h2 hq2 hq3,
    qGenocchiDetNum_three h2 hq2 hq3 hq4, hc1,
    show QAnalogue.qInt q 3 * -(1 / (2 * QAnalogue.qInt q 2)) =
      -(QAnalogue.qInt q 3 / (2 * QAnalogue.qInt q 2)) by ring, map_one, map_neg]; ring

/-- Evaluation $G_{1, q}(x) = 1$ of the first generating-function $q$-Genocchi polynomial. -/
theorem qGenocchiEgfPoly_one (q : K) : qGenocchiEgfPoly q 1 = 1 := by simp [qGenocchiEgfPoly_succ]
/-- Monomial expansion $G_{2, q}(x) = [2]_q x - \frac{[2]_q}{2}$ (generating-function, $2 \ne 0$).
-/
theorem qGenocchiEgfPoly_two (q : K) (h2 : (2 : K) ≠ 0) :
    qGenocchiEgfPoly q 2 = C (QAnalogue.qInt q 2) * X - C (QAnalogue.qInt q 2 / 2) := by
  rw [qGenocchiEgfPoly_succ, qEulerPoly_one q h2, mul_sub, ← C_mul,
    show QAnalogue.qInt q (1 + 1) * (1 / 2 : K) = QAnalogue.qInt q 2 / 2 by ring]
/-- Monomial expansion $G_{3, q}(x) = [3]_q x^2 - \frac{[3]_q [2]_q}{2} x +
\frac{[3]_q}{4} (-1 + q)$ (generating-function convention) when $2 \ne 0$. -/
theorem qGenocchiEgfPoly_three (q : K) (h2 : (2 : K) ≠ 0) :
    qGenocchiEgfPoly q 3 = C (QAnalogue.qInt q 3) * X ^ 2 -
      C (QAnalogue.qInt q 3 * QAnalogue.qInt q 2 / 2) * X +
      C ((QAnalogue.qInt q 3 / 4) * (-1 + q)) := by
  rw [qGenocchiEgfPoly_succ, qEulerPoly_two q h2, mul_add, mul_sub,
    ← mul_assoc (C (QAnalogue.qInt q 3)), ← C_mul, ← C_mul, mul_div_assoc,
    show QAnalogue.qInt q 3 * ((1 / 4 : K) * (-1 + q)) = (QAnalogue.qInt q 3 / 4) * (-1 + q)
      by ring]
/-- Monomial expansion $G_{4, q}(x) = [4]_q x^3 - \frac{[4]_q [3]_q}{2} x^2 +
\frac{[4]_q [3]_q}{4} (-1 + q) x + \frac{[4]_q}{8} (-1 + 2 q + 2 q^2 - q^3)$ under the
generating-function convention when $2 \ne 0$. -/
theorem qGenocchiEgfPoly_four (q : K) (h2 : (2 : K) ≠ 0) :
    qGenocchiEgfPoly q 4 = C (QAnalogue.qInt q 4) * X ^ 3 -
      C (QAnalogue.qInt q 4 * QAnalogue.qInt q 3 / 2) * X ^ 2 +
      C ((QAnalogue.qInt q 4 * QAnalogue.qInt q 3 / 4) * (-1 + q)) * X +
      C ((QAnalogue.qInt q 4 / 8) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3)) := by
  rw [qGenocchiEgfPoly_succ, qEulerPoly_three q h2, mul_add, mul_add, mul_sub,
    ← mul_assoc (C (QAnalogue.qInt q 4)), ← mul_assoc (C (QAnalogue.qInt q 4)),
    ← C_mul, ← C_mul, ← C_mul, mul_div_assoc,
    show QAnalogue.qInt q 4 * ((QAnalogue.qInt q 3 / 4) * (-1 + q)) =
      (QAnalogue.qInt q 4 * QAnalogue.qInt q 3 / 4) * (-1 + q) by ring,
    show QAnalogue.qInt q 4 * ((1 / 8 : K) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3)) =
      (QAnalogue.qInt q 4 / 8) * (-1 + 2 * q + 2 * q ^ 2 - q ^ 3) by ring]

end LowDegreePolynomials

/-! ### Exact $q = 1 / 2$ evaluations and polynomial expansions over `ℝ` -/

section HalfEvaluations

private def HasFiveVals {R : Type*} (a : ℕ → R) (a0 a1 a2 a3 a4 : R) : Prop :=
  a 0 = a0 ∧ a 1 = a1 ∧ a 2 = a2 ∧ a 3 = a3 ∧ a 4 = a4

private lemma qInt_half_vals :
    QAnalogue.qInt (1 / 2 : ℝ) 2 = 3 / 2 ∧ QAnalogue.qInt (1 / 2 : ℝ) 3 = 7 / 4 ∧
      QAnalogue.qInt (1 / 2 : ℝ) 4 = 15 / 8 ∧ QAnalogue.qInt (1 / 2 : ℝ) 5 = 31 / 16 ∧
      QAnalogue.qFactorial (1 / 2 : ℝ) 3 = 21 / 8 := by
  rw [qFactorial_three_eq, qInt_two_eq, qInt_three_eq, qInt_four_eq, qInt_five_eq]; norm_num
private lemma bHalf :
    HasFiveVals (qBernoulliNum (1 / 2 : ℝ)) 1 (-2 / 3) (2 / 21) (1 / 45) (29 / 7812) := by
  obtain ⟨h2, h3, h4, h5, hf3⟩ := qInt_half_vals
  have hq2 : QAnalogue.qInt (1 / 2 : ℝ) 2 ≠ 0 := by rw [h2]; norm_num
  have hq3 : QAnalogue.qInt (1 / 2 : ℝ) 3 ≠ 0 := by rw [h3]; norm_num
  have hq4 : QAnalogue.qInt (1 / 2 : ℝ) 4 ≠ 0 := by rw [h4]; norm_num
  have hq5 : QAnalogue.qInt (1 / 2 : ℝ) 5 ≠ 0 := by rw [h5]; norm_num
  refine ⟨qBernoulliNum_zero _, by rw [qBernoulliNum_one (by norm_num)]; norm_num,
    by rw [qBernoulliNum_two hq2 hq3, hf3]; norm_num,
    by rw [qBernoulliNum_three hq2 hq3 hq4, h2, h4]; norm_num,
    by rw [qBernoulliNum_four hq2 hq3 hq4 hq5, h2, h3, h5]; norm_num⟩
private lemma eHalf :
    HasFiveVals (qEulerNum (1 / 2 : ℝ)) 1 (-1 / 2) (-1 / 8) (3 / 64) (63 / 1024) := by
  obtain ⟨_, _, _, _, hf3⟩ := qInt_half_vals; have h2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨qEulerNum_zero _, by rw [qEulerNum_one _ h2]; norm_num,
    by rw [qEulerNum_two _ h2]; norm_num, by rw [qEulerNum_three _ h2]; norm_num,
    by rw [qEulerNum_four _ h2, hf3]; norm_num⟩
private lemma gdHalf :
    HasFiveVals (qGenocchiDetNum (1 / 2 : ℝ)) 1 (-1 / 3) (-5 / 42) (-11 / 360) (263 / 124992) := by
  obtain ⟨hi2, hi3, hi4, hi5, hf3⟩ := qInt_half_vals
  obtain ⟨hr1, hr2, hr3, hr4⟩ := qGenocchiDetRecip_vals (1 / 2 : ℝ)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hq2 : QAnalogue.qInt (1 / 2 : ℝ) 2 ≠ 0 := by rw [hi2]; norm_num
  have hq3 : QAnalogue.qInt (1 / 2 : ℝ) 3 ≠ 0 := by rw [hi3]; norm_num
  have hq4 : QAnalogue.qInt (1 / 2 : ℝ) 4 ≠ 0 := by rw [hi4]; norm_num
  have hg1 : qGenocchiDetNum (1 / 2 : ℝ) 1 = -1 / 3 := by
    rw [qGenocchiDetNum_one h2 hq2, hi2]; norm_num
  have hg2 : qGenocchiDetNum (1 / 2 : ℝ) 2 = -5 / 42 := by
    rw [qGenocchiDetNum_two h2 hq2 hq3, hf3]; norm_num
  have hg3 : qGenocchiDetNum (1 / 2 : ℝ) 3 = -11 / 360 := by
    rw [qGenocchiDetNum_three h2 hq2 hq3 hq4, hi2, hi4]; norm_num
  refine ⟨qGenocchiDetNum_zero _, hg1, hg2, hg3, ?_⟩; rw [qGenocchiDetNum_def] at hg1 hg2 hg3 ⊢
  rw [qReciprocalSeq_four_eq, hg1, hg2, hg3, hr1, hr2, hr3, hr4, hi2, hi3, hi4, hi5]; norm_num
private lemma geHalf :
    HasFiveVals (qGenocchiEgfNum (1 / 2 : ℝ)) 0 1 (-3 / 4) (-7 / 32) (45 / 512) := by
  obtain ⟨hi2, hi3, hi4, _, _⟩ := qInt_half_vals; have h2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨qGenocchiEgfNum_zero _, qGenocchiEgfNum_one _, ?_, ?_, ?_⟩
  · rw [qGenocchiEgfNum_two _ h2, hi2]; norm_num
  · rw [qGenocchiEgfNum_three _ h2, hi3]; norm_num
  · rw [qGenocchiEgfNum_four _ h2, hi4]; norm_num

private lemma qBinomConv_half_vals {a b : ℕ → ℝ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ}
    (ha : HasFiveVals a a0 a1 a2 a3 a4) (hb : HasFiveVals b b0 b1 b2 b3 b4) :
    qBinomConv (1 / 2 : ℝ) a b 0 = a0 * b0 ∧
      qBinomConv (1 / 2 : ℝ) a b 1 = a0 * b1 + a1 * b0 ∧
      qBinomConv (1 / 2 : ℝ) a b 2 = a0 * b2 + (3 / 2 : ℝ) * a1 * b1 + a2 * b0 ∧
      qBinomConv (1 / 2 : ℝ) a b 3 =
        a0 * b3 + (7 / 4 : ℝ) * a1 * b2 + (7 / 4 : ℝ) * a2 * b1 + a3 * b0 ∧
      qBinomConv (1 / 2 : ℝ) a b 4 =
        a0 * b4 + (15 / 8 : ℝ) * a1 * b3 + (35 / 16 : ℝ) * a2 * b2 +
          (15 / 8 : ℝ) * a3 * b1 + a4 * b0 := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha; obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
  obtain ⟨hi2, hi3, hi4, _, _⟩ := qInt_half_vals
  refine ⟨by simp [ha0, hb0], ?_, ?_, ?_, ?_⟩
  · rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, Nat.sub_zero, Nat.sub_self,
      ha0, ha1, hb0, hb1]; ring
  · rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, QAnalogue.qBinom_self,
      hi2, ha0, ha1, ha2, hb0, hb1, hb2]; ring
  · rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, qBinom_three_two_eq,
      QAnalogue.qBinom_self, hi3, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; ring
  · rw [qBinomConv_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [QAnalogue.qBinom_zero_right, QAnalogue.qBinom_one_right, qBinom_four_two_eq,
      qBinom_four_three_eq, QAnalogue.qBinom_self, hi3, hi4, ha0, ha1, ha2, ha3, ha4,
      hb0, hb1, hb2, hb3, hb4]; ring

private lemma half1_eq {F : ℕ → ℝ[X]} {a b : ℕ → ℝ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ}
    (hF : F = iteratedQAppellSeq (1 / 2 : ℝ) a b) (ha : HasFiveVals a a0 a1 a2 a3 a4)
    (hb : HasFiveVals b b0 b1 b2 b3 b4) (c1 c0 : ℝ) {p : ℝ[X]}
    (hc : a0 * b0 = c1 ∧ a0 * b1 + a1 * b0 = c0 := by norm_num)
    (hp : C c1 * X + C c0 = p := by simp only [map_one, map_neg]; ring) : F 1 = p := by
  obtain ⟨hv0, hv1, _, _, _⟩ := qBinomConv_half_vals ha hb
  rw [hF, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_one_eq, hv0, hv1, hc.1, hc.2, hp]
private lemma half2_eq {F : ℕ → ℝ[X]} {a b : ℕ → ℝ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ}
    (hF : F = iteratedQAppellSeq (1 / 2 : ℝ) a b) (ha : HasFiveVals a a0 a1 a2 a3 a4)
    (hb : HasFiveVals b b0 b1 b2 b3 b4) (c2 c1 c0 : ℝ) {p : ℝ[X]}
    (hc : a0 * b0 = c2 ∧ (3 / 2 : ℝ) * (a0 * b1 + a1 * b0) = c1 ∧
      a0 * b2 + (3 / 2 : ℝ) * a1 * b1 + a2 * b0 = c0 := by norm_num)
    (hp : C c2 * X ^ 2 + C c1 * X + C c0 = p := by simp only [map_one, map_neg]; ring) :
    F 2 = p := by
  obtain ⟨hv0, hv1, hv2, _, _⟩ := qBinomConv_half_vals ha hb
  obtain ⟨hi2, _, _, _, _⟩ := qInt_half_vals
  rw [hF, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_two_eq, hi2, hv0, hv1, hv2, hc.1, hc.2.1,
    hc.2.2, hp]
private lemma half3_eq {F : ℕ → ℝ[X]} {a b : ℕ → ℝ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ}
    (hF : F = iteratedQAppellSeq (1 / 2 : ℝ) a b) (ha : HasFiveVals a a0 a1 a2 a3 a4)
    (hb : HasFiveVals b b0 b1 b2 b3 b4) (c3 c2 c1 c0 : ℝ) {p : ℝ[X]}
    (hc : a0 * b0 = c3 ∧ (7 / 4 : ℝ) * (a0 * b1 + a1 * b0) = c2 ∧
      (7 / 4 : ℝ) * (a0 * b2 + (3 / 2 : ℝ) * a1 * b1 + a2 * b0) = c1 ∧
      a0 * b3 + (7 / 4 : ℝ) * a1 * b2 + (7 / 4 : ℝ) * a2 * b1 + a3 * b0 = c0 := by norm_num)
    (hp : C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = p := by
      simp only [map_one, map_neg]; ring) : F 3 = p := by
  obtain ⟨hv0, hv1, hv2, hv3, _⟩ := qBinomConv_half_vals ha hb
  obtain ⟨_, hi3, _, _, _⟩ := qInt_half_vals
  rw [hF, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_three_eq, hi3, hv0, hv1, hv2, hv3, hc.1,
    hc.2.1, hc.2.2.1, hc.2.2.2, hp]
private lemma half4_eq {F : ℕ → ℝ[X]} {a b : ℕ → ℝ} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℝ}
    (hF : F = iteratedQAppellSeq (1 / 2 : ℝ) a b) (ha : HasFiveVals a a0 a1 a2 a3 a4)
    (hb : HasFiveVals b b0 b1 b2 b3 b4) (c4 c3 c2 c1 c0 : ℝ) {p : ℝ[X]}
    (hc : a0 * b0 = c4 ∧ (15 / 8 : ℝ) * (a0 * b1 + a1 * b0) = c3 ∧
      (35 / 16 : ℝ) * (a0 * b2 + (3 / 2 : ℝ) * a1 * b1 + a2 * b0) = c2 ∧
      (15 / 8 : ℝ) * (a0 * b3 + (7 / 4 : ℝ) * a1 * b2 + (7 / 4 : ℝ) * a2 * b1 + a3 * b0) = c1 ∧
      a0 * b4 + (15 / 8 : ℝ) * a1 * b3 + (35 / 16 : ℝ) * a2 * b2 +
        (15 / 8 : ℝ) * a3 * b1 + a4 * b0 = c0 := by norm_num)
    (hp : C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = p := by
      simp only [map_one, map_neg]; ring) : F 4 = p := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := qBinomConv_half_vals ha hb
  obtain ⟨_, hi3, hi4, _, _⟩ := qInt_half_vals
  have h35 : (1 + (1 / 2 : ℝ) ^ 2) * (7 / 4 : ℝ) = 35 / 16 := by norm_num
  rw [hF, iteratedQAppellSeq_eq_qAppellSeq, qAppellSeq_four_eq, hi3, hi4, hv0, hv1, hv2, hv3, hv4,
    h35, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hp]

/-- At $q = 1 / 2 \in (0, 1)$ over `ℝ`, $B_{4, 1/2} = \frac{29}{7812}$ and
$E_{4, 1/2} = \frac{63}{1024}$, whereas $\frac{q}{1 + q} = \frac{1}{3}$ differs from both
$G_{1, 1/2} = -\frac{1}{3}$ (determinant) and $G_{1, 1/2} = 1$ (generating-function). -/
theorem qGenocchiNum_table6_discrepancy_half :
    qBernoulliNum (1 / 2 : ℝ) 4 = 29 / 7812 ∧ qEulerNum (1 / 2 : ℝ) 4 = 63 / 1024 ∧
      (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 ∧ qGenocchiDetNum (1 / 2 : ℝ) 1 = -1 / 3 ∧
      qGenocchiDetNum (1 / 2 : ℝ) 1 ≠ (1 / 2 : ℝ) / (1 + 1 / 2) ∧
      qGenocchiEgfNum (1 / 2 : ℝ) 1 = 1 ∧
      qGenocchiEgfNum (1 / 2 : ℝ) 1 ≠ (1 / 2 : ℝ) / (1 + 1 / 2) := by
  rw [bHalf.2.2.2.2, eHalf.2.2.2.2, gdHalf.2.1, geHalf.2.1]; norm_num

/-- At $q = 1 / 2 \in (0, 1)$ over `ℝ`, $\frac{2 q^3 + q^2}{(1 + q)^2} = \frac{2}{9}$ and
$\frac{2 q^3 + q^2}{1 + q} = \frac{1}{3}$ are distinct, while the degree-$3$ $q$-Genocchi constant
terms equal $-\frac{11}{360}$ and $-\frac{7}{32}$ under the two conventions. -/
theorem qGenocchiPoly_table7_const_discrepancy_half :
    (2 * (1 / 2 : ℝ) ^ 3 + (1 / 2 : ℝ) ^ 2) / (1 + 1 / 2) ^ 2 = 2 / 9 ∧
      (2 * (1 / 2 : ℝ) ^ 3 + (1 / 2 : ℝ) ^ 2) / (1 + 1 / 2) = 1 / 3 ∧ (2 / 9 : ℝ) ≠ 1 / 3 ∧
      (qGenocchiDetPoly (1 / 2 : ℝ) 3).coeff 0 = -11 / 360 ∧
      (qGenocchiEgfPoly (1 / 2 : ℝ) 3).coeff 0 = -7 / 32 := by
  rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_zero_qGenocchiDetPoly,
    eval_zero_qGenocchiEgfPoly, gdHalf.2.2.2.1, geHalf.2.2.2.1]; norm_num

/-- Evaluation $B_{1, 1/2}^{[2]}(x) = x - \frac{4}{3}$ in `ℝ[X]`. -/
theorem iteratedQBernoulliPoly_half_one :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 1 = X - C (4 / 3 : ℝ) :=
  half1_eq (iteratedQBernoulliPoly_def _) bHalf bHalf 1 (-(4 / 3))
/-- Evaluation $B_{2, 1/2}^{[2]}(x) = x^2 - 2 x + \frac{6}{7}$ in `ℝ[X]`. -/
theorem iteratedQBernoulliPoly_half_two :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 2 = X ^ 2 - C 2 * X + C (6 / 7 : ℝ) :=
  half2_eq (iteratedQBernoulliPoly_def _) bHalf bHalf 1 (-2) (6 / 7)
/-- Evaluation $B_{3, 1/2}^{[2]}(x) = x^3 - \frac{7}{3} x^2 + \frac{3}{2} x - \frac{8}{45}$. -/
theorem iteratedQBernoulliPoly_half_three : iteratedQBernoulliPoly (1 / 2 : ℝ) 3 =
    X ^ 3 - C (7 / 3 : ℝ) * X ^ 2 + C (3 / 2 : ℝ) * X - C (8 / 45 : ℝ) :=
  half3_eq (iteratedQBernoulliPoly_def _) bHalf bHalf 1 (-(7 / 3)) (3 / 2) (-(8 / 45))
/-- Evaluation $B_{4, 1/2}^{[2]}(x) = x^4 - \frac{5}{2} x^3 + \frac{45}{24} x^2 - \frac{8}{24} x -
\frac{221}{7812}$ in `ℝ[X]`. -/
theorem iteratedQBernoulliPoly_half_four :
    iteratedQBernoulliPoly (1 / 2 : ℝ) 4 = X ^ 4 - C (5 / 2 : ℝ) * X ^ 3 +
      C (45 / 24 : ℝ) * X ^ 2 - C (8 / 24 : ℝ) * X - C (221 / 7812 : ℝ) :=
  half4_eq (iteratedQBernoulliPoly_def _) bHalf bHalf 1 (-(5 / 2)) (45 / 24) (-(8 / 24))
    (-(221 / 7812))

/-- Evaluation $E_{1, 1/2}^{[2]}(x) = x - 1$ in `ℝ[X]`. -/
theorem iteratedQEulerPoly_half_one : iteratedQEulerPoly (1 / 2 : ℝ) 1 = X - 1 :=
  half1_eq (iteratedQEulerPoly_def _) eHalf eHalf 1 (-1)
/-- Evaluation $E_{2, 1/2}^{[2]}(x) = x^2 - \frac{3}{2} x + \frac{1}{8}$ in `ℝ[X]`. -/
theorem iteratedQEulerPoly_half_two :
    iteratedQEulerPoly (1 / 2 : ℝ) 2 = X ^ 2 - C (3 / 2 : ℝ) * X + C (1 / 8 : ℝ) :=
  half2_eq (iteratedQEulerPoly_def _) eHalf eHalf 1 (-(3 / 2)) (1 / 8)
/-- Evaluation $E_{3, 1/2}^{[2]}(x) = x^3 - \frac{7}{4} x^2 + \frac{7}{32} x + \frac{5}{16}$. -/
theorem iteratedQEulerPoly_half_three : iteratedQEulerPoly (1 / 2 : ℝ) 3 =
    X ^ 3 - C (7 / 4 : ℝ) * X ^ 2 + C (7 / 32 : ℝ) * X + C (5 / 16 : ℝ) :=
  half3_eq (iteratedQEulerPoly_def _) eHalf eHalf 1 (-(7 / 4)) (7 / 32) (5 / 16)
/-- Evaluation $E_{4, 1/2}^{[2]}(x) = x^4 - \frac{15}{8} x^3 + \frac{35}{128} x^2 +
\frac{75}{128} x + \frac{71}{1024}$ in `ℝ[X]`. -/
theorem iteratedQEulerPoly_half_four :
    iteratedQEulerPoly (1 / 2 : ℝ) 4 = X ^ 4 - C (15 / 8 : ℝ) * X ^ 3 +
      C (35 / 128 : ℝ) * X ^ 2 + C (75 / 128 : ℝ) * X + C (71 / 1024 : ℝ) :=
  half4_eq (iteratedQEulerPoly_def _) eHalf eHalf 1 (-(15 / 8)) (35 / 128) (75 / 128) (71 / 1024)

/-- Evaluation ${}_B E_{1, 1/2}(x) = x - \frac{7}{6}$ in `ℝ[X]`. -/
theorem qBernoulliEulerPoly_half_one : qBernoulliEulerPoly (1 / 2 : ℝ) 1 = X - C (7 / 6 : ℝ) :=
  half1_eq (qBernoulliEulerPoly_def _) eHalf bHalf 1 (-(7 / 6))
/-- Evaluation ${}_B E_{2, 1/2}(x) = x^2 - \frac{7}{4} x + \frac{79}{168}$ in `ℝ[X]`. -/
theorem qBernoulliEulerPoly_half_two :
    qBernoulliEulerPoly (1 / 2 : ℝ) 2 = X ^ 2 - C (7 / 4 : ℝ) * X + C (79 / 168 : ℝ) :=
  half2_eq (qBernoulliEulerPoly_def _) eHalf bHalf 1 (-(7 / 4)) (79 / 168)
/-- Expansion ${}_B E_{3, 1/2}(x) = x^3 - \frac{49}{24} x^2 + \frac{79}{96} x + \frac{379}{2880}$.
-/
theorem qBernoulliEulerPoly_half_three : qBernoulliEulerPoly (1 / 2 : ℝ) 3 =
    X ^ 3 - C (49 / 24 : ℝ) * X ^ 2 + C (79 / 96 : ℝ) * X + C (379 / 2880 : ℝ) :=
  half3_eq (qBernoulliEulerPoly_def _) eHalf bHalf 1 (-(49 / 24)) (79 / 96) (379 / 2880)
/-- Evaluation ${}_B E_{4, 1/2}(x) = x^4 - \frac{35}{16} x^3 + \frac{395}{384} x^2 +
\frac{379}{1536} x - \frac{402305}{9999360}$ in `ℝ[X]`. -/
theorem qBernoulliEulerPoly_half_four :
    qBernoulliEulerPoly (1 / 2 : ℝ) 4 = X ^ 4 - C (35 / 16 : ℝ) * X ^ 3 +
      C (395 / 384 : ℝ) * X ^ 2 + C (379 / 1536 : ℝ) * X - C (402305 / 9999360 : ℝ) :=
  half4_eq (qBernoulliEulerPoly_def _) eHalf bHalf 1 (-(35 / 16)) (395 / 384) (379 / 1536)
    (-(402305 / 9999360))

/-- Evaluation $G_{1, 1/2}^{[2]}(x) = x - \frac{2}{3}$ in `ℝ[X]` (determinant convention). -/
theorem iteratedQGenocchiDetPoly_half_one :
    iteratedQGenocchiDetPoly (1 / 2 : ℝ) 1 = X - C (2 / 3 : ℝ) :=
  half1_eq (iteratedQGenocchiDetPoly_def _) gdHalf gdHalf 1 (-(2 / 3))
/-- Evaluation $G_{2, 1/2}^{[2]}(x) = x^2 - x - \frac{1}{14}$ in `ℝ[X]` (determinant convention). -/
theorem iteratedQGenocchiDetPoly_half_two :
    iteratedQGenocchiDetPoly (1 / 2 : ℝ) 2 = X ^ 2 - X - C (1 / 14 : ℝ) :=
  half2_eq (iteratedQGenocchiDetPoly_def _) gdHalf gdHalf 1 (-1) (-(1 / 14))
/-- Evaluation $G_{3, 1/2}^{[2]}(x) = x^3 - \frac{7}{6} x^2 - \frac{1}{8} x + \frac{7}{90}$
(determinant convention). -/
theorem iteratedQGenocchiDetPoly_half_three : iteratedQGenocchiDetPoly (1 / 2 : ℝ) 3 =
    X ^ 3 - C (7 / 6 : ℝ) * X ^ 2 - C (1 / 8 : ℝ) * X + C (7 / 90 : ℝ) :=
  half3_eq (iteratedQGenocchiDetPoly_def _) gdHalf gdHalf 1 (-(7 / 6)) (-(1 / 8)) (7 / 90)
/-- Evaluation $G_{4, 1/2}^{[2]}(x) = x^4 - \frac{5}{4} x^3 - \frac{5}{32} x^2 + \frac{7}{48} x +
\frac{9175}{124992}$ in `ℝ[X]` (determinant convention). -/
theorem iteratedQGenocchiDetPoly_half_four :
    iteratedQGenocchiDetPoly (1 / 2 : ℝ) 4 = X ^ 4 - C (5 / 4 : ℝ) * X ^ 3 -
      C (5 / 32 : ℝ) * X ^ 2 + C (7 / 48 : ℝ) * X + C (9175 / 124992 : ℝ) :=
  half4_eq (iteratedQGenocchiDetPoly_def _) gdHalf gdHalf 1 (-(5 / 4)) (-(5 / 32)) (7 / 48)
    (9175 / 124992)

/-- Evaluation ${}_B G_{1, 1/2}(x) = x - 1$ in `ℝ[X]` (determinant convention). -/
theorem qBernoulliGenocchiDetPoly_half_one : qBernoulliGenocchiDetPoly (1 / 2 : ℝ) 1 = X - 1 :=
  half1_eq (qBernoulliGenocchiDetPoly_def _) gdHalf bHalf 1 (-1)
/-- Expansion ${}_B G_{2, 1/2}(x) = x^2 - \frac{3}{2} x + \frac{13}{42}$ (determinant). -/
theorem qBernoulliGenocchiDetPoly_half_two :
    qBernoulliGenocchiDetPoly (1 / 2 : ℝ) 2 = X ^ 2 - C (3 / 2 : ℝ) * X + C (13 / 42 : ℝ) :=
  half2_eq (qBernoulliGenocchiDetPoly_def _) gdHalf bHalf 1 (-(3 / 2)) (13 / 42)
/-- Evaluation ${}_B G_{3, 1/2}(x) = x^3 - \frac{7}{4} x^2 + \frac{13}{24} x + \frac{3}{40}$
(determinant convention). -/
theorem qBernoulliGenocchiDetPoly_half_three : qBernoulliGenocchiDetPoly (1 / 2 : ℝ) 3 =
    X ^ 3 - C (7 / 4 : ℝ) * X ^ 2 + C (13 / 24 : ℝ) * X + C (3 / 40 : ℝ) :=
  half3_eq (qBernoulliGenocchiDetPoly_def _) gdHalf bHalf 1 (-(7 / 4)) (13 / 24) (3 / 40)
/-- Evaluation ${}_B G_{4, 1/2}(x) = x^4 - \frac{15}{8} x^3 + \frac{65}{96} x^2 + \frac{9}{64} x +
\frac{95}{17856}$ in `ℝ[X]` (determinant convention). -/
theorem qBernoulliGenocchiDetPoly_half_four :
    qBernoulliGenocchiDetPoly (1 / 2 : ℝ) 4 = X ^ 4 - C (15 / 8 : ℝ) * X ^ 3 +
      C (65 / 96 : ℝ) * X ^ 2 + C (9 / 64 : ℝ) * X + C (95 / 17856 : ℝ) :=
  half4_eq (qBernoulliGenocchiDetPoly_def _) gdHalf bHalf 1 (-(15 / 8)) (65 / 96) (9 / 64)
    (95 / 17856)

/-- Evaluation ${}_E G_{1, 1/2}(x) = x - \frac{5}{6}$ in `ℝ[X]` (determinant convention). -/
theorem qEulerGenocchiDetPoly_half_one :
    qEulerGenocchiDetPoly (1 / 2 : ℝ) 1 = X - C (5 / 6 : ℝ) :=
  half1_eq (qEulerGenocchiDetPoly_def _) gdHalf eHalf 1 (-(5 / 6))
/-- Expansion ${}_E G_{2, 1/2}(x) = x^2 - \frac{5}{4} x + \frac{1}{168}$ (determinant). -/
theorem qEulerGenocchiDetPoly_half_two :
    qEulerGenocchiDetPoly (1 / 2 : ℝ) 2 = X ^ 2 - C (5 / 4 : ℝ) * X + C (1 / 168 : ℝ) :=
  half2_eq (qEulerGenocchiDetPoly_def _) gdHalf eHalf 1 (-(5 / 4)) (1 / 168)
/-- Evaluation ${}_E G_{3, 1/2}(x) = x^3 - \frac{35}{24} x^2 + \frac{1}{96} x + \frac{557}{2880}$
(determinant convention). -/
theorem qEulerGenocchiDetPoly_half_three : qEulerGenocchiDetPoly (1 / 2 : ℝ) 3 =
    X ^ 3 - C (35 / 24 : ℝ) * X ^ 2 + C (1 / 96 : ℝ) * X + C (557 / 2880 : ℝ) :=
  half3_eq (qEulerGenocchiDetPoly_def _) gdHalf eHalf 1 (-(35 / 24)) (1 / 96) (557 / 2880)
/-- Evaluation ${}_E G_{4, 1/2}(x) = x^4 - \frac{25}{16} x^3 + \frac{5}{384} x^2 +
\frac{557}{1536} x + \frac{191045}{1999872}$ in `ℝ[X]` (determinant convention). -/
theorem qEulerGenocchiDetPoly_half_four :
    qEulerGenocchiDetPoly (1 / 2 : ℝ) 4 = X ^ 4 - C (25 / 16 : ℝ) * X ^ 3 +
      C (5 / 384 : ℝ) * X ^ 2 + C (557 / 1536 : ℝ) * X + C (191045 / 1999872 : ℝ) :=
  half4_eq (qEulerGenocchiDetPoly_def _) gdHalf eHalf 1 (-(25 / 16)) (5 / 384) (557 / 1536)
    (191045 / 1999872)

/-- Evaluation $G_{2, 1/2}^{[2]}(x) = \frac{3}{2}$ in `ℝ[X]` (generating-function convention). -/
theorem iteratedQGenocchiEgfPoly_half_two :
    iteratedQGenocchiEgfPoly (1 / 2 : ℝ) 2 = C (3 / 2 : ℝ) :=
  half2_eq (iteratedQGenocchiEgfPoly_def _) geHalf geHalf 0 0 (3 / 2) (by norm_num)
    (by simp only [map_zero]; ring)
/-- Expansion $G_{3, 1/2}^{[2]}(x) = \frac{21}{8} x - \frac{21}{8}$ (generating-function). -/
theorem iteratedQGenocchiEgfPoly_half_three :
    iteratedQGenocchiEgfPoly (1 / 2 : ℝ) 3 = C (21 / 8 : ℝ) * X - C (21 / 8 : ℝ) :=
  half3_eq (iteratedQGenocchiEgfPoly_def _) geHalf geHalf 0 0 (21 / 8) (-(21 / 8)) (by norm_num)
    (by simp only [map_zero, map_neg]; ring)
/-- Evaluation $G_{4, 1/2}^{[2]}(x) = \frac{105}{32} x^2 - \frac{315}{64} x + \frac{105}{256}$
(generating-function convention). -/
theorem iteratedQGenocchiEgfPoly_half_four : iteratedQGenocchiEgfPoly (1 / 2 : ℝ) 4 =
    C (105 / 32 : ℝ) * X ^ 2 - C (315 / 64 : ℝ) * X + C (105 / 256 : ℝ) :=
  half4_eq (iteratedQGenocchiEgfPoly_def _) geHalf geHalf 0 0 (105 / 32) (-(315 / 64)) (105 / 256)
    (by norm_num) (by simp only [map_zero, map_neg]; ring)

/-- Evaluation ${}_B G_{1, 1/2}(x) = 1$ in `ℝ[X]` (generating-function convention). -/
theorem qBernoulliGenocchiEgfPoly_half_one : qBernoulliGenocchiEgfPoly (1 / 2 : ℝ) 1 = 1 :=
  half1_eq (qBernoulliGenocchiEgfPoly_def _) geHalf bHalf 0 1 (by norm_num)
    (by simp only [map_zero, map_one]; ring)
/-- Expansion ${}_B G_{2, 1/2}(x) = \frac{3}{2} x - \frac{7}{4}$ (generating-function). -/
theorem qBernoulliGenocchiEgfPoly_half_two :
    qBernoulliGenocchiEgfPoly (1 / 2 : ℝ) 2 = C (3 / 2 : ℝ) * X - C (7 / 4 : ℝ) :=
  half2_eq (qBernoulliGenocchiEgfPoly_def _) geHalf bHalf 0 (3 / 2) (-(7 / 4)) (by norm_num)
    (by simp only [map_zero, map_neg]; ring)
/-- Evaluation ${}_B G_{3, 1/2}(x) = \frac{7}{4} x^2 - \frac{49}{16} x + \frac{79}{96}$
(generating-function convention). -/
theorem qBernoulliGenocchiEgfPoly_half_three : qBernoulliGenocchiEgfPoly (1 / 2 : ℝ) 3 =
    C (7 / 4 : ℝ) * X ^ 2 - C (49 / 16 : ℝ) * X + C (79 / 96 : ℝ) :=
  half3_eq (qBernoulliGenocchiEgfPoly_def _) geHalf bHalf 0 (7 / 4) (-(49 / 16)) (79 / 96)
    (by norm_num) (by simp only [map_zero, map_neg]; ring)
/-- Evaluation ${}_B G_{4, 1/2}(x) = \frac{15}{8} x^3 - \frac{245}{64} x^2 + \frac{395}{256} x +
\frac{379}{1536}$ in `ℝ[X]` (generating-function convention). -/
theorem qBernoulliGenocchiEgfPoly_half_four :
    qBernoulliGenocchiEgfPoly (1 / 2 : ℝ) 4 = C (15 / 8 : ℝ) * X ^ 3 -
      C (245 / 64 : ℝ) * X ^ 2 + C (395 / 256 : ℝ) * X + C (379 / 1536 : ℝ) :=
  half4_eq (qBernoulliGenocchiEgfPoly_def _) geHalf bHalf 0 (15 / 8) (-(245 / 64)) (395 / 256)
    (379 / 1536) (by norm_num) (by simp only [map_zero, map_neg]; ring)

/-- Evaluation ${}_E G_{1, 1/2}(x) = 1$ in `ℝ[X]` (generating-function convention). -/
theorem qEulerGenocchiEgfPoly_half_one : qEulerGenocchiEgfPoly (1 / 2 : ℝ) 1 = 1 :=
  half1_eq (qEulerGenocchiEgfPoly_def _) geHalf eHalf 0 1 (by norm_num)
    (by simp only [map_zero, map_one]; ring)
/-- Expansion ${}_E G_{2, 1/2}(x) = \frac{3}{2} x - \frac{3}{2}$ (generating-function). -/
theorem qEulerGenocchiEgfPoly_half_two :
    qEulerGenocchiEgfPoly (1 / 2 : ℝ) 2 = C (3 / 2 : ℝ) * X - C (3 / 2 : ℝ) :=
  half2_eq (qEulerGenocchiEgfPoly_def _) geHalf eHalf 0 (3 / 2) (-(3 / 2)) (by norm_num)
    (by simp only [map_zero, map_neg]; ring)
/-- Evaluation ${}_E G_{3, 1/2}(x) = \frac{7}{4} x^2 - \frac{21}{8} x + \frac{7}{32}$
(generating-function convention). -/
theorem qEulerGenocchiEgfPoly_half_three : qEulerGenocchiEgfPoly (1 / 2 : ℝ) 3 =
    C (7 / 4 : ℝ) * X ^ 2 - C (21 / 8 : ℝ) * X + C (7 / 32 : ℝ) :=
  half3_eq (qEulerGenocchiEgfPoly_def _) geHalf eHalf 0 (7 / 4) (-(21 / 8)) (7 / 32)
    (by norm_num) (by simp only [map_zero, map_neg]; ring)
/-- Evaluation ${}_E G_{4, 1/2}(x) = \frac{15}{8} x^3 - \frac{105}{32} x^2 + \frac{105}{256} x +
\frac{75}{128}$ in `ℝ[X]` (generating-function convention). -/
theorem qEulerGenocchiEgfPoly_half_four :
    qEulerGenocchiEgfPoly (1 / 2 : ℝ) 4 = C (15 / 8 : ℝ) * X ^ 3 -
      C (105 / 32 : ℝ) * X ^ 2 + C (105 / 256 : ℝ) * X + C (75 / 128 : ℝ) :=
  half4_eq (qEulerGenocchiEgfPoly_def _) geHalf eHalf 0 (15 / 8) (-(105 / 32)) (105 / 256)
    (75 / 128) (by norm_num) (by simp only [map_zero, map_neg]; ring)

/-- At $q = 1 / 2$ over `ℝ`, the constant term of $E_{2, 1/2}^{[2]}(x)$ equals $\frac{1}{8} \ne
-\frac{1}{16}$ and the linear coefficient of $E_{4, 1/2}^{[2]}(x)$ equals $\frac{75}{128} \ne
\frac{125}{1024}$. -/
theorem iteratedQEulerPoly_half_table8_discrepancy :
    (iteratedQEulerPoly (1 / 2 : ℝ) 2).coeff 0 = 1 / 8 ∧ (1 / 8 : ℝ) ≠ -1 / 16 ∧
      (iteratedQEulerPoly (1 / 2 : ℝ) 4).coeff 1 = 75 / 128 ∧ (75 / 128 : ℝ) ≠ 125 / 1024 := by
  rw [iteratedQEulerPoly_half_two, iteratedQEulerPoly_half_four]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- At $q = 1 / 2$ over `ℝ`, the linear and constant coefficients of ${}_B E_{2, 1/2}(x)$ equal
$-\frac{7}{4} \ne -\frac{3}{2}$ and $\frac{79}{168} \ne \frac{51}{168}$, while the quadratic and
linear coefficients of ${}_B E_{4, 1/2}(x)$ equal $\frac{395}{384} \ne -\frac{445}{384}$ and
$\frac{379}{1536} \ne -\frac{461}{1536}$. -/
theorem qBernoulliEulerPoly_half_table8_discrepancy :
    (qBernoulliEulerPoly (1 / 2 : ℝ) 2).coeff 1 = -7 / 4 ∧ (-7 / 4 : ℝ) ≠ -3 / 2 ∧
      (qBernoulliEulerPoly (1 / 2 : ℝ) 2).coeff 0 = 79 / 168 ∧ (79 / 168 : ℝ) ≠ 51 / 168 ∧
      (qBernoulliEulerPoly (1 / 2 : ℝ) 4).coeff 2 = 395 / 384 ∧ (395 / 384 : ℝ) ≠ -445 / 384 ∧
      (qBernoulliEulerPoly (1 / 2 : ℝ) 4).coeff 1 = 379 / 1536 ∧
      (379 / 1536 : ℝ) ≠ -461 / 1536 := by
  rw [qBernoulliEulerPoly_half_two, qBernoulliEulerPoly_half_four]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

end HalfEvaluations

end Papers.arxiv_1606_04265
