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
# Hessenberg Determinant Representations for Special 2-Iterated and Mixed $q$-Appell Families

This module formalizes the $(n + 1) \times (n + 1)$ Hessenberg determinant representations
(without leading denominator factors, $\beta_{0, q} = 1$) for the normalized base $q$-Appell,
2-iterated $q$-Appell, and mixed-type $q$-Appell polynomial and number families from Section 3
(Remarks 3.1–3.4 and Definitions 3.1–3.9) of Subuhi Khan and Mumtaz Riyasat, *"Determinant
approach to the 2-Iterated $q$-Appell and mixed type $q$-Appell polynomials"*
(`arXiv:1606.04265v1`).

## Main declarations

* Polynomial determinant representations:
  `qBernoulliPoly_eq_det`, `qEulerPoly_eq_det`, `qGenocchiDetPoly_eq_det`,
  `iteratedQBernoulliPoly_eq_det`, `iteratedQEulerPoly_eq_det`,
  `iteratedQGenocchiDetPoly_eq_det`, `qBernoulliEulerPoly_eq_det`,
  `qBernoulliGenocchiDetPoly_eq_det`, `qEulerGenocchiDetPoly_eq_det`.
* Scalar number determinant representations at $x = 0$:
  `qBernoulliNum_eq_det`, `qEulerNum_eq_det`, `qGenocchiDetNum_eq_det`,
  `iteratedQBernoulliNum_eq_det`, `iteratedQEulerNum_eq_det`,
  `iteratedQGenocchiDetNum_eq_det`, `qBernoulliEulerNum_eq_det`,
  `qBernoulliGenocchiDetNum_eq_det`, `qEulerGenocchiDetNum_eq_det`.

## Source correspondence

* `2IqAP_Final.tex` (`arXiv:1606.04265v1`):
  - Section 3, Remark 3.1 and Definitions 3.1–3.3, eqs. (3.12)–(3.14) (lines 615–688):
    `qBernoulliPoly_eq_det`, `qEulerPoly_eq_det`, `qGenocchiDetPoly_eq_det`.
  - Section 3, Remark 3.2 and Definitions 3.4–3.6, eqs. (3.15)–(3.17) (lines 691–762):
    `iteratedQBernoulliPoly_eq_det`, `iteratedQEulerPoly_eq_det`,
    `iteratedQGenocchiDetPoly_eq_det`.
  - Section 3, Definitions 3.7–3.9, eqs. (3.18)–(3.20) (lines 766–830):
    `qBernoulliEulerPoly_eq_det`, `qBernoulliGenocchiDetPoly_eq_det`,
    `qEulerGenocchiDetPoly_eq_det`.
  - Section 3, Remarks 3.3–3.4 (lines 832–838):
    `qBernoulliNum_eq_det`, `qEulerNum_eq_det`, `qGenocchiDetNum_eq_det`,
    `iteratedQBernoulliNum_eq_det`, `iteratedQEulerNum_eq_det`,
    `iteratedQGenocchiDetNum_eq_det`, `qBernoulliEulerNum_eq_det`,
    `qBernoulliGenocchiDetNum_eq_det`, `qEulerGenocchiDetNum_eq_det`.

## Formalization notes

* **Section 3, Definitions 3.3, 3.6, 3.8, 3.9 (`arXiv:1606.04265v1`, lines 667–830)**:
  the determinant definitions for the $q$-Genocchi family and its 2-iterated and mixed counterparts
  use the normalized reciprocal sequence $\beta_{0, q} = 1$,
  $\beta_{i, q} = \frac{1}{2 [i + 1]_q}$ ($i \ge 1$), corresponding to `qGenocchiDetPoly` and
  `qGenocchiDetNum` (`G_{0, q}(x) = 1`).
-/

@[expose] public section

namespace Papers.arxiv_1606_04265

open Finset Polynomial Matrix QCalculus
open scoped Polynomial

section SpecialDeterminants

variable {K : Type*} [Field K]

private lemma qAppellSeq_eq_det_of_recip (q : K) (a beta : ℕ → K) (n : ℕ) (hbeta0 : beta 0 = 1)
    (hrec : Polynomial.qBinomConv q a beta = Polynomial.qDeltaSeq K) :
    Polynomial.qAppellSeq q a n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (fun k ↦ Polynomial.X ^ k)
          (fun k ↦ Polynomial.C (beta k)) n).det := by
  have h := qAppellSeq_eq_div_det q a beta n (by simp [hbeta0]) hrec
  rw [hbeta0, one_pow, div_one, map_pow, map_neg, map_one] at h
  exact h

private lemma iteratedQAppellSeq_eq_det_of_recip (q : K) (a b beta : ℕ → K) (n : ℕ)
    (hb0 : b 0 = 1) (hbeta0 : beta 0 = 1)
    (hrec : Polynomial.qBinomConv q a beta = Polynomial.qDeltaSeq K) :
    Polynomial.iteratedQAppellSeq q a b n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (Polynomial.qAppellSeq q b)
          (fun k ↦ Polynomial.C (beta k)) n).det := by
  have h := iteratedQAppellSeq_eq_div_det q a b beta n hb0 (by simp [hbeta0]) hrec
  rw [hbeta0, one_pow, div_one, map_pow, map_neg, map_one] at h
  exact h

private lemma eval_zero_eq_det_of_eq_det (q : K) (P A2 : ℕ → K[X]) (beta : ℕ → K) (n : ℕ)
    (hdet : P n = (-1 : K[X]) ^ n *
      (qAppellDetMatrix (Polynomial.C q) A2 (fun k ↦ Polynomial.C (beta k)) n).det) :
    (P n).eval 0 =
      (-1 : K) ^ n * (qAppellDetMatrix q (fun k ↦ (A2 k).eval 0) beta n).det := by
  have heval := congrArg (Polynomial.evalRingHom (0 : K)) hdet
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det, RingHom.mapMatrix_apply,
    map_qAppellDetMatrix] at heval
  simpa using heval

private lemma eval_zero_X_pow_eq_qDeltaSeq :
    (fun k : ℕ ↦ ((Polynomial.X : K[X]) ^ k).eval 0) = Polynomial.qDeltaSeq K := by
  funext k; cases k <;> simp

/-- Determinant representation of the $q$-Bernoulli polynomials $B_{n, q}(x)$ over a field `K`. -/
theorem qBernoulliPoly_eq_det (q : K) (n : ℕ) :
    qBernoulliPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (fun k ↦ Polynomial.X ^ k)
          (fun k ↦ Polynomial.C (qBernoulliRecipSeq q k)) n).det := by
  rw [qBernoulliPoly_def]
  exact qAppellSeq_eq_det_of_recip q _ _ n (qBernoulliRecipSeq_zero q)
    (qBinomConv_qBernoulliNum_recip q)

/-- Determinant representation of the $q$-Euler polynomials $E_{n, q}(x)$ over a field `K`. -/
theorem qEulerPoly_eq_det (q : K) (n : ℕ) :
    qEulerPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (fun k ↦ Polynomial.X ^ k)
          (fun k ↦ Polynomial.C (qEulerRecipSeq K k)) n).det := by
  rw [qEulerPoly_def]
  exact qAppellSeq_eq_det_of_recip q _ _ n (qEulerRecipSeq_zero K)
    (qBinomConv_qEulerNum_recip q)

/-- Determinant representation of the normalized $q$-Genocchi polynomials $G_{n, q}(x)$ over a field
`K`. -/
theorem qGenocchiDetPoly_eq_det (q : K) (n : ℕ) :
    qGenocchiDetPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (fun k ↦ Polynomial.X ^ k)
          (fun k ↦ Polynomial.C (qGenocchiDetRecipSeq q k)) n).det := by
  rw [qGenocchiDetPoly_def]
  exact qAppellSeq_eq_det_of_recip q _ _ n (qGenocchiDetRecipSeq_zero q)
    (qBinomConv_qGenocchiDetNum_recip q)

/-- Determinant representation of the 2-iterated $q$-Bernoulli polynomials $B_{n, q}^{[2]}(x)$ over
a field `K`. -/
theorem iteratedQBernoulliPoly_eq_det (q : K) (n : ℕ) :
    iteratedQBernoulliPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (qBernoulliPoly q)
          (fun k ↦ Polynomial.C (qBernoulliRecipSeq q k)) n).det := by
  rw [iteratedQBernoulliPoly_def, qBernoulliPoly_def]
  exact iteratedQAppellSeq_eq_det_of_recip q _ _ _ n (qBernoulliNum_zero q)
    (qBernoulliRecipSeq_zero q) (qBinomConv_qBernoulliNum_recip q)

/-- Determinant representation of the 2-iterated $q$-Euler polynomials $E_{n, q}^{[2]}(x)$ over a
field `K`. -/
theorem iteratedQEulerPoly_eq_det (q : K) (n : ℕ) :
    iteratedQEulerPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (qEulerPoly q)
          (fun k ↦ Polynomial.C (qEulerRecipSeq K k)) n).det := by
  rw [iteratedQEulerPoly_def, qEulerPoly_def]
  exact iteratedQAppellSeq_eq_det_of_recip q _ _ _ n (qEulerNum_zero q)
    (qEulerRecipSeq_zero K) (qBinomConv_qEulerNum_recip q)

/-- Determinant representation of the normalized 2-iterated $q$-Genocchi polynomials
$G_{n, q}^{[2]}(x)$ over a field `K`. -/
theorem iteratedQGenocchiDetPoly_eq_det (q : K) (n : ℕ) :
    iteratedQGenocchiDetPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (qGenocchiDetPoly q)
          (fun k ↦ Polynomial.C (qGenocchiDetRecipSeq q k)) n).det := by
  rw [iteratedQGenocchiDetPoly_def, qGenocchiDetPoly_def]
  exact iteratedQAppellSeq_eq_det_of_recip q _ _ _ n (qGenocchiDetNum_zero q)
    (qGenocchiDetRecipSeq_zero q) (qBinomConv_qGenocchiDetNum_recip q)

/-- Determinant representation of the $q$-Bernoulli–Euler polynomials ${}_B E_{n, q}(x)$ over a
field `K`. -/
theorem qBernoulliEulerPoly_eq_det (q : K) (n : ℕ) :
    qBernoulliEulerPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (qBernoulliPoly q)
          (fun k ↦ Polynomial.C (qEulerRecipSeq K k)) n).det := by
  rw [qBernoulliEulerPoly_def, qBernoulliPoly_def]
  exact iteratedQAppellSeq_eq_det_of_recip q _ _ _ n (qBernoulliNum_zero q)
    (qEulerRecipSeq_zero K) (qBinomConv_qEulerNum_recip q)

/-- Determinant representation of the normalized $q$-Bernoulli–Genocchi polynomials
${}_B G_{n, q}(x)$ over a field `K`. -/
theorem qBernoulliGenocchiDetPoly_eq_det (q : K) (n : ℕ) :
    qBernoulliGenocchiDetPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (qBernoulliPoly q)
          (fun k ↦ Polynomial.C (qGenocchiDetRecipSeq q k)) n).det := by
  rw [qBernoulliGenocchiDetPoly_def, qBernoulliPoly_def]
  exact iteratedQAppellSeq_eq_det_of_recip q _ _ _ n (qBernoulliNum_zero q)
    (qGenocchiDetRecipSeq_zero q) (qBinomConv_qGenocchiDetNum_recip q)

/-- Determinant representation of the normalized $q$-Euler–Genocchi polynomials ${}_E G_{n, q}(x)$
over a field `K`. -/
theorem qEulerGenocchiDetPoly_eq_det (q : K) (n : ℕ) :
    qEulerGenocchiDetPoly q n =
      (-1 : K[X]) ^ n *
        (qAppellDetMatrix (Polynomial.C q) (qEulerPoly q)
          (fun k ↦ Polynomial.C (qGenocchiDetRecipSeq q k)) n).det := by
  rw [qEulerGenocchiDetPoly_def, qEulerPoly_def]
  exact iteratedQAppellSeq_eq_det_of_recip q _ _ _ n (qEulerNum_zero q)
    (qGenocchiDetRecipSeq_zero q) (qBinomConv_qGenocchiDetNum_recip q)

/-- Scalar determinant representation of the $q$-Bernoulli numbers $B_{n, q}$ over a field `K`. -/
theorem qBernoulliNum_eq_det (q : K) (n : ℕ) :
    qBernoulliNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (Polynomial.qDeltaSeq K)
          (qBernoulliRecipSeq q) n).det := by
  have h := eval_zero_eq_det_of_eq_det q _ _ _ n (qBernoulliPoly_eq_det q n)
  rwa [eval_zero_qBernoulliPoly, eval_zero_X_pow_eq_qDeltaSeq] at h

/-- Scalar determinant representation of the $q$-Euler numbers $E_{n, q}$ over a field `K`. -/
theorem qEulerNum_eq_det (q : K) (n : ℕ) :
    qEulerNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (Polynomial.qDeltaSeq K)
          (qEulerRecipSeq K) n).det := by
  have h := eval_zero_eq_det_of_eq_det q _ _ _ n (qEulerPoly_eq_det q n)
  rwa [eval_zero_qEulerPoly, eval_zero_X_pow_eq_qDeltaSeq] at h

/-- Scalar determinant representation of the normalized $q$-Genocchi numbers $G_{n, q}$ over a field
`K`. -/
theorem qGenocchiDetNum_eq_det (q : K) (n : ℕ) :
    qGenocchiDetNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (Polynomial.qDeltaSeq K)
          (qGenocchiDetRecipSeq q) n).det := by
  have h := eval_zero_eq_det_of_eq_det q _ _ _ n (qGenocchiDetPoly_eq_det q n)
  rwa [eval_zero_qGenocchiDetPoly, eval_zero_X_pow_eq_qDeltaSeq] at h

/-- Scalar determinant representation of the 2-iterated $q$-Bernoulli numbers $B_{n, q}^{[2]}$ over
a field `K`. -/
theorem iteratedQBernoulliNum_eq_det (q : K) (n : ℕ) :
    iteratedQBernoulliNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (qBernoulliNum q)
          (qBernoulliRecipSeq q) n).det := by
  simpa using eval_zero_eq_det_of_eq_det q _ _ _ n (iteratedQBernoulliPoly_eq_det q n)

/-- Scalar determinant representation of the 2-iterated $q$-Euler numbers $E_{n, q}^{[2]}$ over a
field `K`. -/
theorem iteratedQEulerNum_eq_det (q : K) (n : ℕ) :
    iteratedQEulerNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (qEulerNum q)
          (qEulerRecipSeq K) n).det := by
  simpa using eval_zero_eq_det_of_eq_det q _ _ _ n (iteratedQEulerPoly_eq_det q n)

/-- Scalar determinant representation of the normalized 2-iterated $q$-Genocchi numbers
$G_{n, q}^{[2]}$ over a field `K`. -/
theorem iteratedQGenocchiDetNum_eq_det (q : K) (n : ℕ) :
    iteratedQGenocchiDetNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (qGenocchiDetNum q)
          (qGenocchiDetRecipSeq q) n).det := by
  simpa using eval_zero_eq_det_of_eq_det q _ _ _ n (iteratedQGenocchiDetPoly_eq_det q n)

/-- Scalar determinant representation of the $q$-Bernoulli–Euler numbers ${}_B E_{n, q}$ over a
field `K`. -/
theorem qBernoulliEulerNum_eq_det (q : K) (n : ℕ) :
    qBernoulliEulerNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (qBernoulliNum q)
          (qEulerRecipSeq K) n).det := by
  simpa using eval_zero_eq_det_of_eq_det q _ _ _ n (qBernoulliEulerPoly_eq_det q n)

/-- Scalar determinant representation of the normalized $q$-Bernoulli–Genocchi numbers
${}_B G_{n, q}$ over a field `K`. -/
theorem qBernoulliGenocchiDetNum_eq_det (q : K) (n : ℕ) :
    qBernoulliGenocchiDetNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (qBernoulliNum q)
          (qGenocchiDetRecipSeq q) n).det := by
  simpa using eval_zero_eq_det_of_eq_det q _ _ _ n (qBernoulliGenocchiDetPoly_eq_det q n)

/-- Scalar determinant representation of the normalized $q$-Euler–Genocchi numbers ${}_E G_{n, q}$
over a field `K`. -/
theorem qEulerGenocchiDetNum_eq_det (q : K) (n : ℕ) :
    qEulerGenocchiDetNum q n =
      (-1 : K) ^ n *
        (qAppellDetMatrix q (qEulerNum q)
          (qGenocchiDetRecipSeq q) n).det := by
  simpa using eval_zero_eq_det_of_eq_det q _ _ _ n (qEulerGenocchiDetPoly_eq_det q n)

end SpecialDeterminants

end Papers.arxiv_1606_04265
