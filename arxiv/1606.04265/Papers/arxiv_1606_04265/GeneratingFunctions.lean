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
# Formal and Analytic Generating Functions for Special $q$-Appell Families

This module establishes both the formal power series generating-function identities over fields and
the closed-form analytic `HasSum` / `tsum` generating functions over $\mathbb{R}$ ($0 < q < 1$) for
all base $q$-Appell, 2-iterated $q$-Appell, and mixed-type $q$-Appell number and polynomial
families in Sections 1–3 of Subuhi Khan and Mumtaz Riyasat, *"Determinant approach to the
2-Iterated $q$-Appell and mixed type $q$-Appell polynomials"* (`arXiv:1606.04265v1`):

1. **Formal power series generating functions**: proves in `K⟦X⟧` over any field `K` with
   nonvanishing positive $q$-integers ($[n + 1]_q \ne 0$) and $2 \ne 0$ (when $2$ appears in
   denominators) the formal $q$-exponential generating-function equations for the $q$-Bernoulli,
   $q$-Euler, generating-function $q$-Genocchi, and normalized determinant $q$-Genocchi numbers.
2. **Analytic majorant and reciprocal series theorem**: proves $1 \le [m + 1]_q$ and $1 \le [n]_q!$
   for $0 \le q$ in $\mathbb{R}$, establishes by strong induction the uniform geometric majorant
   $|\mathrm{qReciprocalSeq}\,q\,\beta\,1\,n| (1 / 2)^n / [n]_q! \le 1$ whenever $|\beta_k| \le 1$
   for all $k \ge 1$, and deduces absolute convergence and the reciprocal series product identity
   on $|t| < 1 / 2$ for $0 < q < 1$.
3. **Closed-form analytic generating functions and witnesses**: derives nonvanishing of the
   $q$-exponential denominators and closed-form `HasSum` and `tsum` generating functions on
   $|t| < 1 / 2$, $|(1 - q)(x t)| < 1$ for the $q$-Bernoulli, $q$-Euler, and $q$-Genocchi numbers
   and polynomials, the 2-iterated $q$-Bernoulli, $q$-Euler, and $q$-Genocchi polynomials, and the
   mixed $q$-Bernoulli–Euler, $q$-Bernoulli–Genocchi, and $q$-Euler–Genocchi polynomials (under
   both $q$-Genocchi conventions, including the real square-root form for $0 \le t < 1 / 2$),
   together with concrete intended-domain and discrepancy witnesses at $q = 1 / 2, t = 1 / 4$.

## Main declarations

* Formal power series identities:
  `constantCoeff_qAppellEgf`, `constantCoeff_qExpSeries`, `qAppellEgf_qDeltaSeq`,
  `qExpSeries_sub_one_mul_qBernoulliNum_egf`, `qExpSeries_add_one_mul_qEulerNum_egf`,
  `qAppellEgf_qGenocchiEgfNum`, `qExpSeries_add_one_mul_qGenocchiEgfNum_egf`,
  `qExpSeries_add_X_sub_one_mul_qGenocchiDetNum_egf`.
* Analytic majorant and reciprocal series:
  `one_le_qInt`, `one_le_qFactorial`,
  `abs_qReciprocalSeq_mul_half_pow_div_qFactorial_le_one`,
  `summable_abs_qReciprocalSeq_egf`, `summable_abs_egf_of_abs_le_one`,
  `tsum_qReciprocalSeq_egf_mul_tsum_egf`, `hasSum_qReciprocalSeq_egf`.
* Analytic number generating functions:
  `mul_tsum_qBernoulliRecipSeq_egf`, `qExp_ne_one_of_ne_zero`,
  `hasSum_qBernoulliNum_egf`, `tsum_qBernoulliNum_egf`,
  `tsum_qEulerRecipSeq_egf`, `qExp_add_one_ne_zero`,
  `hasSum_qEulerNum_egf`, `tsum_qEulerNum_egf`,
  `hasSum_qGenocchiEgfNum_egf`, `tsum_qGenocchiEgfNum_egf`,
  `mul_tsum_qGenocchiDetRecipSeq_egf`, `qExp_add_sub_one_ne_zero`,
  `hasSum_qGenocchiDetNum_egf`, `tsum_qGenocchiDetNum_egf`.
* Analytic polynomial generating functions:
  `hasSum_qBernoulliPoly_egf`, `tsum_qBernoulliPoly_egf`,
  `hasSum_qEulerPoly_egf`, `tsum_qEulerPoly_egf`,
  `hasSum_qGenocchiEgfPoly_egf`, `tsum_qGenocchiEgfPoly_egf`,
  `hasSum_qGenocchiDetPoly_egf`, `tsum_qGenocchiDetPoly_egf`,
  `hasSum_iteratedQBernoulliPoly_egf`, `tsum_iteratedQBernoulliPoly_egf`,
  `hasSum_iteratedQEulerPoly_egf`, `tsum_iteratedQEulerPoly_egf`,
  `hasSum_iteratedQGenocchiEgfPoly_egf`, `tsum_iteratedQGenocchiEgfPoly_egf`,
  `hasSum_iteratedQGenocchiDetPoly_egf`, `tsum_iteratedQGenocchiDetPoly_egf`,
  `hasSum_qBernoulliEulerPoly_egf`, `tsum_qBernoulliEulerPoly_egf`,
  `hasSum_qBernoulliGenocchiEgfPoly_egf`, `tsum_qBernoulliGenocchiEgfPoly_egf`,
  `hasSum_qBernoulliGenocchiDetPoly_egf`, `tsum_qBernoulliGenocchiDetPoly_egf`,
  `hasSum_qEulerGenocchiEgfPoly_egf`, `tsum_qEulerGenocchiEgfPoly_egf`,
  `hasSum_qEulerGenocchiEgfPoly_egf_sqrt`, `hasSum_qEulerGenocchiDetPoly_egf`,
  `tsum_qEulerGenocchiEgfPoly_egf_sqrt`, `tsum_qEulerGenocchiDetPoly_egf`.
* Intended-domain and discrepancy witnesses:
  `hasSum_qBernoulliEulerPoly_egf_half_witness`,
  `qGenocchiDet_egf_ne_qGenocchiEgf_egf_half`.

## Source correspondence

* `2IqAP_Final.tex` (`arXiv:1606.04265v1`):
  - Section 1, Table 1 (I–III, lines 129–168):
    `qExpSeries_sub_one_mul_qBernoulliNum_egf`,
    `qExpSeries_add_one_mul_qEulerNum_egf`, `qAppellEgf_qGenocchiEgfNum`,
    `qExpSeries_add_one_mul_qGenocchiEgfNum_egf`, `hasSum_qBernoulliNum_egf`,
    `tsum_qBernoulliNum_egf`, `hasSum_qBernoulliPoly_egf`,
    `tsum_qBernoulliPoly_egf`, `hasSum_qEulerNum_egf`,
    `tsum_qEulerNum_egf`, `hasSum_qEulerPoly_egf`,
    `tsum_qEulerPoly_egf`, `hasSum_qGenocchiEgfNum_egf`,
    `tsum_qGenocchiEgfNum_egf`, `hasSum_qGenocchiEgfPoly_egf`,
    `tsum_qGenocchiEgfPoly_egf`.
  - Section 2, Table 2 (I–III, lines 278–325):
    `hasSum_iteratedQBernoulliPoly_egf`, `tsum_iteratedQBernoulliPoly_egf`,
    `hasSum_iteratedQEulerPoly_egf`, `tsum_iteratedQEulerPoly_egf`,
    `hasSum_iteratedQGenocchiEgfPoly_egf`, `tsum_iteratedQGenocchiEgfPoly_egf`,
    `hasSum_iteratedQGenocchiDetPoly_egf`, `tsum_iteratedQGenocchiDetPoly_egf`.
  - Section 2, Table 3 (I–III, lines 334–378):
    `hasSum_qBernoulliEulerPoly_egf`, `tsum_qBernoulliEulerPoly_egf`,
    `hasSum_qBernoulliGenocchiEgfPoly_egf`, `hasSum_qEulerGenocchiEgfPoly_egf`,
    `tsum_qBernoulliGenocchiEgfPoly_egf`, `tsum_qEulerGenocchiEgfPoly_egf`,
    `hasSum_qBernoulliGenocchiDetPoly_egf`, `hasSum_qEulerGenocchiDetPoly_egf`,
    `tsum_qBernoulliGenocchiDetPoly_egf`, `tsum_qEulerGenocchiDetPoly_egf`,
    `hasSum_qEulerGenocchiEgfPoly_egf_sqrt`,
    `tsum_qEulerGenocchiEgfPoly_egf_sqrt`.
  - Section 3, Definition 3.3, eq. (3.14) (lines 667–688):
    `qExpSeries_add_X_sub_one_mul_qGenocchiDetNum_egf`,
    `mul_tsum_qGenocchiDetRecipSeq_egf`, `qExp_add_sub_one_ne_zero`,
    `hasSum_qGenocchiDetNum_egf`, `tsum_qGenocchiDetNum_egf`,
    `hasSum_qGenocchiDetPoly_egf`, `tsum_qGenocchiDetPoly_egf`,
    `qGenocchiDet_egf_ne_qGenocchiEgf_egf_half`.

## Formalization notes

* **Section 1, Table 1 III vs. Section 3, Definitions 3.3, 3.6, 3.8, 3.9 (`arXiv:1606.04265v1`,
  lines 160–165 and 667–830) — generating functions for the two $q$-Genocchi conventions**:
  Table 1 III specifies the generating function $\frac{2 t}{e_q(t) + 1}$ (`qGenocchiEgfNum` /
  `qGenocchiEgfPoly`), whereas Definition 3.3 defines a monic degree-$n$ $q$-Appell determinant
  family with reciprocal sequence $\beta_{0, q} = 1$, $\beta_{i, q} = \frac{1}{2 [i + 1]_q}$ for
  $i \ge 1$ (`qGenocchiDetNum` / `qGenocchiDetPoly`), whose generating function is
  $\frac{2 t}{e_q(t) + t - 1}$ (`hasSum_qGenocchiDetNum_egf`,
  `qExpSeries_add_X_sub_one_mul_qGenocchiDetNum_egf`). Both generating functions and all
  induced 2-iterated and mixed polynomial generating functions are formalized, and
  `qGenocchiDet_egf_ne_qGenocchiEgf_egf_half` witnesses that the two analytic generating
  functions take distinct values at $q = 1 / 2, t = 1 / 4$.
* **Section 2, Table 3 III (`arXiv:1606.04265v1`, lines 370–376) — formalization note on the real
  square-root generating function for $q$-Euler–Genocchi polynomials**: Table 3 III writes the
  product of $\frac{2}{e_q(t) + 1}$ and $\frac{2 t}{e_q(t) + 1}$ as
  $\left(\frac{2 t^{1/2}}{e_q(t) + 1}\right)^2 e_q(x t)$. Over $\mathbb{R}$, the square-root form
  requires $t \ge 0$ (`hasSum_qEulerGenocchiEgfPoly_egf_sqrt`), whereas the algebraically
  expanded rational form $\frac{4 t}{(e_q(t) + 1)^2} e_q(x t)$ holds on the full two-sided disk
  $|t| < 1 / 2$ (`hasSum_qEulerGenocchiEgfPoly_egf`).
-/

@[expose] public section

namespace Papers.arxiv_1606_04265

open Finset Polynomial PowerSeries Matrix QCalculus
open scoped Polynomial

/-! ### Formal power series generating functions -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Constant term evaluation `constantCoeff (qAppellEgf q a) = a 0` over a commutative ring `R`. -/
@[simp, grind =]
theorem constantCoeff_qAppellEgf (q : R) (a : ℕ → R) : constantCoeff (qAppellEgf q a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp

/-- Constant term evaluation `constantCoeff (qExpSeries q) = 1` over a commutative ring `R`. -/
@[simp, grind =]
theorem constantCoeff_qExpSeries (q : R) : constantCoeff (qExpSeries q) = 1 := by
  rw [qExpSeries_def, constantCoeff_qAppellEgf]

/-- The formal $q$-exponential generating series of `Polynomial.qDeltaSeq R` is `1`. -/
@[simp, grind =]
theorem qAppellEgf_qDeltaSeq (q : R) : qAppellEgf q (Polynomial.qDeltaSeq R) = 1 := by
  ext n; cases n <;> simp

end CommRing

section Field

open QAnalogue

variable {K : Type*} [Field K]

private lemma isUnit_qFactorial_of_qInt_ne_zero {q : K} (hq : ∀ n : ℕ, qInt q (n + 1) ≠ 0)
    (n : ℕ) : IsUnit (qFactorial q n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ]; exact ih.mul (hq n).isUnit

/-- Formal power series generating-function identity $(e_q(X) - 1) \sum_{n = 0}^\infty B_{n, q}
\frac{X^n}{[n]_q!} = X$ for the $q$-Bernoulli numbers over a field `K` when $[n + 1]_q \ne 0$ for
all `n`. -/
theorem qExpSeries_sub_one_mul_qBernoulliNum_egf {q : K} (hq : ∀ n : ℕ, qInt q (n + 1) ≠ 0) :
    (qExpSeries q - 1) * qAppellEgf q (qBernoulliNum q) = PowerSeries.X := by
  have hrecip : qExpSeries q - 1 =
      PowerSeries.X * qAppellEgf q (qBernoulliRecipSeq q) := by
    ext n; cases n with
    | zero => simp
    | succ n =>
      simp only [map_sub, coeff_qExpSeries, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        sub_zero, coeff_succ_X_mul, coeff_qAppellEgf, qBernoulliRecipSeq_def, qFactorial_succ,
        Ring.inverse_eq_inv', one_div]
      rw [mul_inv, mul_comm]
  rw [hrecip, mul_assoc, qAppellEgf_mul_qAppellEgf q (isUnit_qFactorial_of_qInt_ne_zero hq),
    qBinomConv_recip_qBernoulliNum, qAppellEgf_qDeltaSeq, mul_one]

/-- Formal power series generating-function identity $(e_q(X) + 1) \sum_{n = 0}^\infty E_{n, q}
\frac{X^n}{[n]_q!} = 2$ for the $q$-Euler numbers over a field `K` when $[n + 1]_q \ne 0$ for all
`n` and `2 ≠ 0`. -/
theorem qExpSeries_add_one_mul_qEulerNum_egf {q : K} (hq : ∀ n : ℕ, qInt q (n + 1) ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    (qExpSeries q + 1) * qAppellEgf q (qEulerNum q) = 2 := by
  have hrecip : qExpSeries q + 1 = 2 * qAppellEgf q (qEulerRecipSeq K) := by
    ext n; cases n with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff, map_add, constantCoeff_qExpSeries, map_one, map_mul,
        map_ofNat, constantCoeff_qAppellEgf, qEulerRecipSeq_zero, mul_one]
      norm_num
    | succ n =>
      simp only [map_add, coeff_qExpSeries, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        add_zero, PowerSeries.coeff_ofNat_mul, coeff_qAppellEgf, qEulerRecipSeq_succ]
      rw [← mul_assoc, mul_one_div_cancel h2, one_mul]
  rw [hrecip, mul_assoc, qAppellEgf_mul_qAppellEgf q (isUnit_qFactorial_of_qInt_ne_zero hq),
    qBinomConv_recip_qEulerNum, qAppellEgf_qDeltaSeq, mul_one]

/-- Formal power series shift identity $\sum_{n = 0}^\infty G_{n, q} \frac{X^n}{[n]_q!} =
X \sum_{n = 0}^\infty E_{n, q} \frac{X^n}{[n]_q!}$ relating the generating-function $q$-Genocchi
numbers to the $q$-Euler numbers over a field `K` when $[n + 1]_q \ne 0$ for all `n`. -/
theorem qAppellEgf_qGenocchiEgfNum {q : K} (hq : ∀ n : ℕ, qInt q (n + 1) ≠ 0) :
    qAppellEgf q (qGenocchiEgfNum q) =
      PowerSeries.X * qAppellEgf q (qEulerNum q) := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_qAppellEgf, qGenocchiEgfNum_succ, qFactorial_succ,
      Ring.inverse_eq_inv', coeff_succ_X_mul]
    have hqn : qInt q (n + 1) ≠ 0 := hq n
    field_simp [hqn]

/-- Formal power series generating-function identity $(e_q(X) + 1) \sum_{n = 0}^\infty G_{n, q}
\frac{X^n}{[n]_q!} = 2 X$ for the generating-function $q$-Genocchi numbers over a field `K` when
$[n + 1]_q \ne 0$ for all `n` and `2 ≠ 0`. -/
theorem qExpSeries_add_one_mul_qGenocchiEgfNum_egf {q : K} (hq : ∀ n : ℕ, qInt q (n + 1) ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    (qExpSeries q + 1) * qAppellEgf q (qGenocchiEgfNum q) = 2 * PowerSeries.X := by
  rw [qAppellEgf_qGenocchiEgfNum hq, ← mul_assoc, mul_right_comm _ PowerSeries.X,
    qExpSeries_add_one_mul_qEulerNum_egf hq h2]

/-- Formal power series generating-function identity $(e_q(X) + X - 1) \sum_{n = 0}^\infty G_{n, q}
\frac{X^n}{[n]_q!} = 2 X$ for the normalized determinant $q$-Genocchi numbers over a field `K` when
$[n + 1]_q \ne 0$ for all `n` and `2 ≠ 0`. -/
theorem qExpSeries_add_X_sub_one_mul_qGenocchiDetNum_egf {q : K} (hq : ∀ n : ℕ, qInt q (n + 1) ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    (qExpSeries q + PowerSeries.X - 1) * qAppellEgf q (qGenocchiDetNum q) =
      2 * PowerSeries.X := by
  have hrecip : qExpSeries q + PowerSeries.X - 1 =
      2 * (PowerSeries.X * qAppellEgf q (qGenocchiDetRecipSeq q)) := by
    ext n; rcases n with _ | _ | n
    · simp
    · simp only [Nat.zero_add, map_sub, map_add, coeff_qExpSeries, qFactorial_one_right,
        Ring.inverse_one, coeff_one_X, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        sub_zero, PowerSeries.coeff_ofNat_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
        constantCoeff_qAppellEgf, qGenocchiDetRecipSeq_zero, mul_one]
      norm_num
    · have h1 : n + 2 ≠ 1 := by omega
      simp only [map_sub, map_add, coeff_qExpSeries, PowerSeries.coeff_X, h1, ↓reduceIte, add_zero,
        PowerSeries.coeff_one, Nat.succ_ne_zero, sub_zero, PowerSeries.coeff_ofNat_mul,
        coeff_succ_X_mul, coeff_qAppellEgf, qGenocchiDetRecipSeq_succ,
        qFactorial_succ (q := q) (n + 1), Ring.inverse_eq_inv', one_div]
      have hq2 : qInt q (n + 2) ≠ 0 := hq (n + 1)
      field_simp [h2, hq2]
  rw [hrecip, ← mul_assoc, mul_assoc (2 * PowerSeries.X),
    qAppellEgf_mul_qAppellEgf q (isUnit_qFactorial_of_qInt_ne_zero hq),
    qBinomConv_recip_qGenocchiDetNum, qAppellEgf_qDeltaSeq, mul_one]

end Field

open QAnalogue

/-! ### Analytic majorant and reciprocal series over `ℝ` -/

/-- For $0 \le q$ in `ℝ` and every `m : ℕ`, $1 \le [m + 1]_q$. -/
theorem one_le_qInt {q : ℝ} (hq : 0 ≤ q) (m : ℕ) : 1 ≤ qInt q (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [qInt_succ]; exact le_add_of_le_of_nonneg ih (pow_nonneg hq _)

/-- For $0 \le q$ in `ℝ` and every `n : ℕ`, $1 \le [n]_q!$. -/
theorem one_le_qFactorial {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 1 ≤ qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ]; exact one_le_mul_of_one_le_of_one_le ih (one_le_qInt hq n)

private lemma qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) : 0 ≤ qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]; exact add_nonneg (mul_nonneg (pow_nonneg hq _) (ih (k + 1))) (ih k)

private lemma sum_Icc_half_pow (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (m + 1), (1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ih, pow_succ (1 / 2 : ℝ) (m + 1)]; ring

/-- Uniform majorant bound $|\mathrm{qReciprocalSeq}\,q\,\beta\,1\,n| (1 / 2)^n / [n]_q! \le 1$
over `ℝ` for $0 \le q$ whenever $|\beta_k| \le 1$ for all $k \ge 1$. -/
theorem abs_qReciprocalSeq_mul_half_pow_div_qFactorial_le_one {q : ℝ} {beta : ℕ → ℝ}
    (hq : 0 ≤ q) (hbeta : ∀ k ≥ 1, |beta k| ≤ 1) (n : ℕ) :
    |qReciprocalSeq q beta 1 n| * (1 / 2 : ℝ) ^ n / qFactorial q n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [qReciprocalSeq_succ, neg_one_mul, abs_neg]
      have hfn1 : 0 < qFactorial q (n + 1) := qFactorial_pos hq (n + 1)
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
      calc
        |∑ k ∈ Finset.Icc 1 (n + 1),
            qBinom q (n + 1) k * beta k * qReciprocalSeq q beta 1 (n + 1 - k)| *
            (1 / 2 : ℝ) ^ (n + 1) / qFactorial q (n + 1)
          ≤ (∑ k ∈ Finset.Icc 1 (n + 1),
              |qBinom q (n + 1) k * beta k * qReciprocalSeq q beta 1 (n + 1 - k)|) *
              (1 / 2 : ℝ) ^ (n + 1) / qFactorial q (n + 1) := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.Icc 1 (n + 1),
              |qBinom q (n + 1) k * beta k * qReciprocalSeq q beta 1 (n + 1 - k)| *
                (1 / 2 : ℝ) ^ (n + 1) / qFactorial q (n + 1) := by
            rw [Finset.sum_mul, Finset.sum_div]
        _ ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hfk : 0 < qFactorial q k := qFactorial_pos hq k
            have hfnk : 0 < qFactorial q (n + 1 - k) := qFactorial_pos hq (n + 1 - k)
            have hsplit :
                |qBinom q (n + 1) k * beta k * qReciprocalSeq q beta 1 (n + 1 - k)| *
                  (1 / 2 : ℝ) ^ (n + 1) / qFactorial q (n + 1) =
                ((|beta k| / qFactorial q k) *
                  (|qReciprocalSeq q beta 1 (n + 1 - k)| *
                    (1 / 2 : ℝ) ^ (n + 1 - k) / qFactorial q (n + 1 - k))) * (1 / 2 : ℝ) ^ k := by
              rw [abs_mul, abs_mul, abs_of_nonneg (qBinom_nonneg hq (n + 1) k),
                show (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 1 - k) by
                  rw [← pow_add, Nat.add_sub_of_le hk.2],
                div_mul_div_comm, div_mul_eq_mul_div]
              apply (div_eq_div_iff hfn1.ne' (mul_ne_zero hfk.ne' hfnk.ne')).mpr
              rw [← qBinom_mul_qFactorial_mul_qFactorial q hk.2]; ring
            rw [hsplit]
            have hb_le : |beta k| / qFactorial q k ≤ 1 :=
              (div_le_one hfk).mpr ((hbeta k hk.1).trans (one_le_qFactorial hq k))
            have hr_le : |qReciprocalSeq q beta 1 (n + 1 - k)| *
                (1 / 2 : ℝ) ^ (n + 1 - k) / qFactorial q (n + 1 - k) ≤ 1 :=
              ih (n + 1 - k) (by omega)
            have hprod_le : (|beta k| / qFactorial q k) *
                (|qReciprocalSeq q beta 1 (n + 1 - k)| *
                  (1 / 2 : ℝ) ^ (n + 1 - k) / qFactorial q (n + 1 - k)) ≤ 1 :=
              (mul_le_mul_of_nonneg_left hr_le (by positivity)).trans
                (by simpa only [mul_one] using hb_le)
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (by norm_num) k)
        _ = 1 - (1 / 2 : ℝ) ^ (n + 1) := sum_Icc_half_pow n
        _ ≤ 1 := sub_le_self 1 hpow_nn

/-- Absolute summability of the reciprocal $q$-exponential generating series on $|t| < 1 / 2$ over
`ℝ` for $0 \le q$ whenever $|\beta_k| \le 1$ for all $k \ge 1$. -/
theorem summable_abs_qReciprocalSeq_egf {q t : ℝ} {beta : ℕ → ℝ} (hq : 0 ≤ q)
    (hbeta : ∀ k ≥ 1, |beta k| ≤ 1) (ht : |t| < 1 / 2) :
    Summable fun n : ℕ ↦ |qReciprocalSeq q beta 1 n * t ^ n / qFactorial q n| := by
  have hgeom : Summable fun n : ℕ ↦ (2 * |t|) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hgeom
  have hfn : 0 < qFactorial q n := qFactorial_pos hq n
  have hrew : |qReciprocalSeq q beta 1 n * t ^ n / qFactorial q n| =
      (|qReciprocalSeq q beta 1 n| * (1 / 2 : ℝ) ^ n / qFactorial q n) * (2 * |t|) ^ n := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hfn, div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    ring_nf
  rw [hrew]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (abs_qReciprocalSeq_mul_half_pow_div_qFactorial_le_one hq hbeta n) (by positivity)

/-- Absolute summability of $\sum_{n = 0}^\infty \beta_n t^n / [n]_q!$ on $|t| < 1 / 2$ over `ℝ`
for $0 \le q$ when $\beta_0 = 1$ and $|\beta_k| \le 1$ for all $k \ge 1$. -/
theorem summable_abs_egf_of_abs_le_one {q t : ℝ} {beta : ℕ → ℝ} (hq : 0 ≤ q)
    (hbeta0 : beta 0 = 1) (hbeta : ∀ k ≥ 1, |beta k| ≤ 1) (ht : |t| < 1 / 2) :
    Summable fun n : ℕ ↦ |beta n * t ^ n / qFactorial q n| := by
  have hgeom : Summable fun n : ℕ ↦ |t| ^ n :=
    summable_geometric_of_lt_one (abs_nonneg t) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hgeom
  have hfn : 0 < qFactorial q n := qFactorial_pos hq n
  have hbn : |beta n| ≤ 1 := by
    cases n with
    | zero => simp [hbeta0]
    | succ k => exact hbeta (k + 1) (Nat.succ_pos k)
  rw [abs_div, abs_mul, abs_pow, abs_of_pos hfn, mul_div_right_comm]
  have hdiv : |beta n| / qFactorial q n ≤ 1 :=
    (div_le_one hfn).mpr (hbn.trans (one_le_qFactorial hq n))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg t) n)

/-- Analytic Cauchy-product inversion identity on $|t| < 1 / 2$ over `ℝ` for $0 < q < 1$: if
$\beta_0 = 1$ and $|\beta_k| \le 1$ for all $k \ge 1$, then the reciprocal $q$-exponential series
and the $\beta$-series multiply to `1`. -/
theorem tsum_qReciprocalSeq_egf_mul_tsum_egf {q t : ℝ} {beta : ℕ → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hbeta0 : beta 0 = 1) (hbeta : ∀ k ≥ 1, |beta k| ≤ 1) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, qReciprocalSeq q beta 1 n * t ^ n / qFactorial q n) *
      (∑' n : ℕ, beta n * t ^ n / qFactorial q n) = 1 := by
  have hsum := hasSum_iteratedQAppellSeq_egf_real (x := 0) hq0 hq1 (by simp)
    (summable_abs_qReciprocalSeq_egf hq0.le hbeta ht)
    (summable_abs_egf_of_abs_le_one hq0.le hbeta0 hbeta ht)
  rw [zero_mul, qExp_zero, mul_one] at hsum
  have hdelta : HasSum (fun n : ℕ ↦
      (iteratedQAppellSeq q (qReciprocalSeq q beta 1) beta n).eval 0 * t ^ n / qFactorial q n)
      1 := by
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
    rw [eval_zero_iteratedQAppellSeq, qReciprocalSeq_qBinomConv q (by simp [hbeta0])]
    cases n <;> simp
  exact hsum.unique hdelta

private lemma tsum_egf_ne_zero_of_abs_le_one {q t : ℝ} {beta : ℕ → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hbeta0 : beta 0 = 1) (hbeta : ∀ k ≥ 1, |beta k| ≤ 1) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, beta n * t ^ n / qFactorial q n) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (tsum_qReciprocalSeq_egf_mul_tsum_egf hq0 hq1 hbeta0 hbeta ht)

/-- Analytic reciprocal generating-function evaluation (`HasSum` form) on $|t| < 1 / 2$ over `ℝ`
for $0 < q < 1$: if $\beta_0 = 1$ and $|\beta_k| \le 1$ for all $k \ge 1$, then
$\sum_{n = 0}^\infty \mathrm{qReciprocalSeq}\,q\,\beta\,1\,n \frac{t^n}{[n]_q!} =
\left(\sum_{n = 0}^\infty \beta_n \frac{t^n}{[n]_q!}\right)^{-1}$. -/
theorem hasSum_qReciprocalSeq_egf {q t : ℝ} {beta : ℕ → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hbeta0 : beta 0 = 1) (hbeta : ∀ k ≥ 1, |beta k| ≤ 1) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ qReciprocalSeq q beta 1 n * t ^ n / qFactorial q n)
      (1 / ∑' n : ℕ, beta n * t ^ n / qFactorial q n) := by
  have hprod := tsum_qReciprocalSeq_egf_mul_tsum_egf hq0 hq1 hbeta0 hbeta ht
  have hne := right_ne_zero_of_mul_eq_one hprod
  have heq : (∑' n : ℕ, qReciprocalSeq q beta 1 n * t ^ n / qFactorial q n) =
      1 / ∑' n : ℕ, beta n * t ^ n / qFactorial q n :=
    mul_right_cancel₀ hne (by rw [hprod, one_div_mul_cancel hne])
  rw [← heq]
  exact (summable_abs_qReciprocalSeq_egf hq0.le hbeta ht).of_abs.hasSum

/-! ### Closed-form analytic number generating functions -/

private lemma norm_q_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖q‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1

private lemma summable_qExp_of_abs_lt_half {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) : Summable fun n : ℕ ↦ t ^ n / qFactorial q n := by
  have hx : ‖(1 - q) * t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg t]
  exact summable_qExp_term (norm_q_lt_one hq0 hq1) hx

private lemma abs_qBernoulliRecipSeq_le_one {q : ℝ} (hq : 0 ≤ q) (k : ℕ) (_ : k ≥ 1) :
    |qBernoulliRecipSeq q k| ≤ 1 := by
  have hpos : 0 < qInt q (k + 1) := qInt_pos hq (Nat.succ_pos k)
  rw [qBernoulliRecipSeq_def, abs_of_pos (one_div_pos.mpr hpos)]
  exact (div_le_one hpos).mpr (one_le_qInt hq k)

private lemma summable_abs_qBernoulliNum_egf {q t : ℝ} (hq : 0 ≤ q) (ht : |t| < 1 / 2) :
    Summable fun n : ℕ ↦ |qBernoulliNum q n * t ^ n / qFactorial q n| := by
  rw [qBernoulliNum_def]
  exact summable_abs_qReciprocalSeq_egf hq (abs_qBernoulliRecipSeq_le_one hq) ht

private lemma abs_qEulerRecipSeq_le_one (k : ℕ) (hk : k ≥ 1) : |qEulerRecipSeq ℝ k| ≤ 1 := by
  cases k with
  | zero => omega
  | succ m => norm_num [qEulerRecipSeq_succ]

private lemma summable_abs_qEulerNum_egf {q t : ℝ} (hq : 0 ≤ q) (ht : |t| < 1 / 2) :
    Summable fun n : ℕ ↦ |qEulerNum q n * t ^ n / qFactorial q n| := by
  rw [qEulerNum_def]; exact summable_abs_qReciprocalSeq_egf hq abs_qEulerRecipSeq_le_one ht

private lemma summable_abs_qGenocchiEgfNum_egf {q t : ℝ} (hq : 0 ≤ q) (ht : |t| < 1 / 2) :
    Summable fun n : ℕ ↦ |qGenocchiEgfNum q n * t ^ n / qFactorial q n| := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun n : ℕ ↦ |qGenocchiEgfNum q (n + 1) * t ^ (n + 1) / qFactorial q (n + 1)|) =
      fun n : ℕ ↦ |t| * |qEulerNum q n * t ^ n / qFactorial q n| := by
    funext n
    have hqn : qInt q (n + 1) ≠ 0 := (qInt_pos hq (Nat.succ_pos n)).ne'
    rw [qGenocchiEgfNum_succ, qFactorial_succ, pow_succ', ← abs_mul]
    congr 1; field_simp [hqn]
  rw [heq]; exact (summable_abs_qEulerNum_egf hq ht).mul_left |t|

private lemma abs_qGenocchiDetRecipSeq_le_one {q : ℝ} (hq : 0 ≤ q) (k : ℕ) (hk : k ≥ 1) :
    |qGenocchiDetRecipSeq q k| ≤ 1 := by
  cases k with
  | zero => omega
  | succ m =>
    have hpos : 0 < 2 * qInt q (m + 2) := mul_pos two_pos (qInt_pos hq (by omega))
    rw [qGenocchiDetRecipSeq_succ, abs_of_pos (one_div_pos.mpr hpos)]
    exact (div_le_one hpos).mpr (by linarith [one_le_qInt hq (m + 1)])

private lemma summable_abs_qGenocchiDetNum_egf {q t : ℝ} (hq : 0 ≤ q) (ht : |t| < 1 / 2) :
    Summable fun n : ℕ ↦ |qGenocchiDetNum q n * t ^ n / qFactorial q n| := by
  rw [qGenocchiDetNum_def]
  exact summable_abs_qReciprocalSeq_egf hq (abs_qGenocchiDetRecipSeq_le_one hq) ht

/-- Analytic identity $t \sum_{n = 0}^\infty \frac{t^n}{[n + 1]_q [n]_q!} = e_q(t) - 1$ for
$0 < q < 1$ and $|t| < 1 / 2$ in `ℝ`. -/
theorem mul_tsum_qBernoulliRecipSeq_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    t * (∑' n : ℕ, qBernoulliRecipSeq q n * t ^ n / qFactorial q n) = qExp q t - 1 := by
  have he := summable_qExp_of_abs_lt_half hq0 hq1 ht
  have hexp : qExp q t = 1 + ∑' n : ℕ, t ^ (n + 1) / qFactorial q (n + 1) := by
    rw [qExp_def, he.tsum_eq_zero_add]; simp
  rw [hexp, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hqn : qInt q (n + 1) ≠ 0 := (qInt_pos hq0.le (Nat.succ_pos n)).ne'
  rw [qBernoulliRecipSeq_def, qFactorial_succ, pow_succ']; field_simp [hqn]

/-- Nonvanishing $e_q(t) \ne 1$ for $0 < q < 1$, $|t| < 1 / 2$, and $t \ne 0$ in `ℝ`. -/
theorem qExp_ne_one_of_ne_zero {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) : qExp q t ≠ 1 := by
  apply sub_ne_zero.mp; rw [← mul_tsum_qBernoulliRecipSeq_egf hq0 hq1 ht]
  exact mul_ne_zero ht0 (tsum_egf_ne_zero_of_abs_le_one hq0 hq1
    (qBernoulliRecipSeq_zero q) (abs_qBernoulliRecipSeq_le_one hq0.le) ht)

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty B_{n, q} \frac{t^n}{[n]_q!} = \frac{t}{e_q(t) - 1}$ for the $q$-Bernoulli
numbers when $0 < q < 1$, $|t| < 1 / 2$, and $t \ne 0$. -/
theorem hasSum_qBernoulliNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ qBernoulliNum q n * t ^ n / qFactorial q n) (t / (qExp q t - 1)) := by
  have h := hasSum_qReciprocalSeq_egf hq0 hq1 (qBernoulliRecipSeq_zero q)
    (abs_qBernoulliRecipSeq_le_one hq0.le) ht
  have hval : (1 / ∑' n : ℕ, qBernoulliRecipSeq q n * t ^ n / qFactorial q n) =
      t / (qExp q t - 1) := by
    rw [← mul_tsum_qBernoulliRecipSeq_egf hq0 hq1 ht]
    simpa only [mul_one] using (mul_div_mul_left (1 : ℝ) _ ht0).symm
  rwa [← qBernoulliNum_def, hval] at h

/-- Closed-form analytic generating function (`tsum` form) for the $q$-Bernoulli numbers when
$0 < q < 1$, $|t| < 1 / 2$, and $t \ne 0$. -/
theorem tsum_qBernoulliNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) :
    (∑' n : ℕ, qBernoulliNum q n * t ^ n / qFactorial q n) = t / (qExp q t - 1) :=
  (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0).tsum_eq

/-- Analytic evaluation $\sum_{n = 0}^\infty \beta_{n, q}^{(E)} \frac{t^n}{[n]_q!} =
\frac{e_q(t) + 1}{2}$ of the $q$-Euler reciprocal series for $0 < q < 1$ and $|t| < 1 / 2$. -/
theorem tsum_qEulerRecipSeq_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, qEulerRecipSeq ℝ n * t ^ n / qFactorial q n) = (qExp q t + 1) / 2 := by
  have he := summable_qExp_of_abs_lt_half hq0 hq1 ht
  have hf := (summable_abs_egf_of_abs_le_one hq0.le (qEulerRecipSeq_zero ℝ)
    abs_qEulerRecipSeq_le_one ht).of_abs
  have hexp : ∑' n : ℕ, t ^ (n + 1) / qFactorial q (n + 1) = qExp q t - 1 := by
    have h0 := he.tsum_eq_zero_add
    simp only [pow_zero, qFactorial_zero, div_one] at h0; linarith [qExp_def q t]
  rw [hf.tsum_eq_zero_add]
  simp only [qEulerRecipSeq_zero, pow_zero, qFactorial_zero, mul_one, div_one, qEulerRecipSeq_succ,
    mul_div_assoc (1 / 2 : ℝ), tsum_mul_left, hexp]
  ring

/-- Nonvanishing $e_q(t) + 1 \ne 0$ for $0 < q < 1$ and $|t| < 1 / 2$ in `ℝ`. -/
theorem qExp_add_one_ne_zero {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    qExp q t + 1 ≠ 0 := fun h0 ↦ by
  have hne := tsum_egf_ne_zero_of_abs_le_one hq0 hq1 (qEulerRecipSeq_zero ℝ)
    abs_qEulerRecipSeq_le_one ht
  rw [tsum_qEulerRecipSeq_egf hq0 hq1 ht, h0, zero_div] at hne; exact hne rfl

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty E_{n, q} \frac{t^n}{[n]_q!} = \frac{2}{e_q(t) + 1}$ for the $q$-Euler numbers
when $0 < q < 1$ and $|t| < 1 / 2$. -/
theorem hasSum_qEulerNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ qEulerNum q n * t ^ n / qFactorial q n) (2 / (qExp q t + 1)) := by
  have h := hasSum_qReciprocalSeq_egf hq0 hq1 (qEulerRecipSeq_zero ℝ) abs_qEulerRecipSeq_le_one ht
  rwa [← qEulerNum_def, tsum_qEulerRecipSeq_egf hq0 hq1 ht, one_div_div] at h

/-- Closed-form analytic generating function (`tsum` form) for the $q$-Euler numbers when
$0 < q < 1$ and $|t| < 1 / 2$. -/
theorem tsum_qEulerNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, qEulerNum q n * t ^ n / qFactorial q n) = 2 / (qExp q t + 1) :=
  (hasSum_qEulerNum_egf hq0 hq1 ht).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty G_{n, q} \frac{t^n}{[n]_q!} = \frac{2 t}{e_q(t) + 1}$ for the
generating-function $q$-Genocchi numbers when $0 < q < 1$ and $|t| < 1 / 2$. -/
theorem hasSum_qGenocchiEgfNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ qGenocchiEgfNum q n * t ^ n / qFactorial q n)
      (2 * t / (qExp q t + 1)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, qGenocchiEgfNum_zero, zero_mul, zero_div, sub_zero]
  have hsum : HasSum (fun n : ℕ ↦ t * (qEulerNum q n * t ^ n / qFactorial q n))
      (2 * t / (qExp q t + 1)) := by
    simpa only [mul_div_assoc', mul_comm t 2] using (hasSum_qEulerNum_egf hq0 hq1 ht).mul_left t
  refine hsum.congr_fun fun n ↦ ?_
  have hqn : qInt q (n + 1) ≠ 0 := (qInt_pos hq0.le (Nat.succ_pos n)).ne'
  rw [qGenocchiEgfNum_succ, qFactorial_succ, pow_succ']; field_simp [hqn]

/-- Closed-form analytic generating function (`tsum` form) for the generating-function $q$-Genocchi
numbers when $0 < q < 1$ and $|t| < 1 / 2$. -/
theorem tsum_qGenocchiEgfNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, qGenocchiEgfNum q n * t ^ n / qFactorial q n) = 2 * t / (qExp q t + 1) :=
  (hasSum_qGenocchiEgfNum_egf hq0 hq1 ht).tsum_eq

/-- Analytic identity $2 t \sum_{n = 0}^\infty \beta_{n, q}^{(G)} \frac{t^n}{[n]_q!} =
e_q(t) + t - 1$ for the normalized determinant $q$-Genocchi reciprocal series when $0 < q < 1$ and
$|t| < 1 / 2$. -/
theorem mul_tsum_qGenocchiDetRecipSeq_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) :
    2 * t * (∑' n : ℕ, qGenocchiDetRecipSeq q n * t ^ n / qFactorial q n) = qExp q t + t - 1 := by
  have he := summable_qExp_of_abs_lt_half hq0 hq1 ht
  have he1 : Summable fun n : ℕ ↦ t ^ (n + 1) / qFactorial q (n + 1) :=
    (summable_nat_add_iff 1).mpr he
  have hf := (summable_abs_egf_of_abs_le_one hq0.le (qGenocchiDetRecipSeq_zero q)
    (abs_qGenocchiDetRecipSeq_le_one hq0.le) ht).of_abs
  have hexp : ∑' n : ℕ, t ^ (n + 2) / qFactorial q (n + 2) = qExp q t - 1 - t := by
    have h0 := he.tsum_eq_zero_add; have h1 := he1.tsum_eq_zero_add
    simp only [Nat.zero_add, pow_zero, pow_one, qFactorial_zero, qFactorial_one_right, div_one]
      at h0 h1
    linarith [qExp_def q t]
  rw [hf.tsum_eq_zero_add]
  simp only [qGenocchiDetRecipSeq_zero, pow_zero, qFactorial_zero, mul_one, div_one, mul_add,
    ← tsum_mul_left]
  have htail : (∑' n : ℕ, 2 * t * (qGenocchiDetRecipSeq q (n + 1) * t ^ (n + 1) /
      qFactorial q (n + 1))) = ∑' n : ℕ, t ^ (n + 2) / qFactorial q (n + 2) := by
    refine tsum_congr fun n ↦ ?_
    have hq2 : qInt q (n + 2) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
    rw [qGenocchiDetRecipSeq_succ, qFactorial_succ q (n + 1), pow_succ' t (n + 1)]
    field_simp [hq2]
  rw [htail, hexp]; ring

/-- Nonvanishing $e_q(t) + t - 1 \ne 0$ for $0 < q < 1$, $|t| < 1 / 2$, and $t \ne 0$ in `ℝ`. -/
theorem qExp_add_sub_one_ne_zero {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) : qExp q t + t - 1 ≠ 0 := by
  rw [← mul_tsum_qGenocchiDetRecipSeq_egf hq0 hq1 ht]
  exact mul_ne_zero (mul_ne_zero two_ne_zero ht0) (tsum_egf_ne_zero_of_abs_le_one hq0 hq1
    (qGenocchiDetRecipSeq_zero q) (abs_qGenocchiDetRecipSeq_le_one hq0.le) ht)

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty G_{n, q} \frac{t^n}{[n]_q!} = \frac{2 t}{e_q(t) + t - 1}$ for the normalized
determinant $q$-Genocchi numbers when $0 < q < 1$, $|t| < 1 / 2$, and $t \ne 0$. -/
theorem hasSum_qGenocchiDetNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ qGenocchiDetNum q n * t ^ n / qFactorial q n)
      (2 * t / (qExp q t + t - 1)) := by
  have h := hasSum_qReciprocalSeq_egf hq0 hq1 (qGenocchiDetRecipSeq_zero q)
    (abs_qGenocchiDetRecipSeq_le_one hq0.le) ht
  have hval : (1 / ∑' n : ℕ, qGenocchiDetRecipSeq q n * t ^ n / qFactorial q n) =
      2 * t / (qExp q t + t - 1) := by
    rw [← mul_tsum_qGenocchiDetRecipSeq_egf hq0 hq1 ht]
    simpa only [mul_one] using (mul_div_mul_left (1 : ℝ) _ (mul_ne_zero two_ne_zero ht0)).symm
  rwa [← qGenocchiDetNum_def, hval] at h

/-- Closed-form analytic generating function (`tsum` form) for the normalized determinant
$q$-Genocchi numbers when $0 < q < 1$, $|t| < 1 / 2$, and $t \ne 0$. -/
theorem tsum_qGenocchiDetNum_egf {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) :
    (∑' n : ℕ, qGenocchiDetNum q n * t ^ n / qFactorial q n) = 2 * t / (qExp q t + t - 1) :=
  (hasSum_qGenocchiDetNum_egf hq0 hq1 ht ht0).tsum_eq

/-! ### Closed-form analytic polynomial generating functions -/

private lemma hasSum_qAppellSeq_egf_of_hasSum {q x t A : ℝ} {a : ℕ → ℝ} {P : ℕ → ℝ[X]}
    (hP : P = qAppellSeq q a) (hq0 : 0 < q) (hq1 : q < 1) (hxt : |(1 - q) * (x * t)| < 1)
    (ha_abs : Summable fun n : ℕ ↦ |a n * t ^ n / qFactorial q n|)
    (ha_sum : HasSum (fun n : ℕ ↦ a n * t ^ n / qFactorial q n) A) :
    HasSum (fun n : ℕ ↦ (P n).eval x * t ^ n / qFactorial q n) (A * qExp q (x * t)) := by
  subst hP
  have hxt' : ‖(1 - q) * (x * t)‖ < 1 := by rwa [Real.norm_eq_abs]
  have ha' : Summable fun n : ℕ ↦ ‖a n * t ^ n / qFactorial q n‖ := by
    simpa only [Real.norm_eq_abs] using ha_abs
  have h := hasSum_qAppellSeq_egf (norm_q_lt_one hq0 hq1) hxt' ha'
  rwa [ha_sum.tsum_eq] at h

private lemma hasSum_iteratedQAppellSeq_egf_of_hasSum {q x t A B C : ℝ} {a b : ℕ → ℝ}
    {P : ℕ → ℝ[X]} (hP : P = iteratedQAppellSeq q a b) (hq0 : 0 < q) (hq1 : q < 1)
    (hxt : |(1 - q) * (x * t)| < 1) (ha_abs : Summable fun n : ℕ ↦ |a n * t ^ n / qFactorial q n|)
    (hb_abs : Summable fun n : ℕ ↦ |b n * t ^ n / qFactorial q n|)
    (ha_sum : HasSum (fun n : ℕ ↦ a n * t ^ n / qFactorial q n) A)
    (hb_sum : HasSum (fun n : ℕ ↦ b n * t ^ n / qFactorial q n) B) (hC : A * B = C) :
    HasSum (fun n : ℕ ↦ (P n).eval x * t ^ n / qFactorial q n) (C * qExp q (x * t)) := by
  subst hP
  have h := hasSum_iteratedQAppellSeq_egf_real hq0 hq1 hxt ha_abs hb_abs
  rwa [ha_sum.tsum_eq, hb_sum.tsum_eq, hC] at h

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty B_{n, q}(x) \frac{t^n}{[n]_q!} = \frac{t}{e_q(t) - 1} e_q(x t)$ for the
$q$-Bernoulli polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_qBernoulliPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qBernoulliPoly q n).eval x * t ^ n / qFactorial q n)
      ((t / (qExp q t - 1)) * qExp q (x * t)) :=
  hasSum_qAppellSeq_egf_of_hasSum (qBernoulliPoly_def q) hq0 hq1 hxt
    (summable_abs_qBernoulliNum_egf hq0.le ht) (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0)

/-- Closed-form analytic generating function (`tsum` form) for the $q$-Bernoulli polynomials when
$0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_qBernoulliPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qBernoulliPoly q n).eval x * t ^ n / qFactorial q n) =
      (t / (qExp q t - 1)) * qExp q (x * t) :=
  (hasSum_qBernoulliPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty E_{n, q}(x) \frac{t^n}{[n]_q!} = \frac{2}{e_q(t) + 1} e_q(x t)$ for the
$q$-Euler polynomials when $0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_qEulerPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qEulerPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 / (qExp q t + 1)) * qExp q (x * t)) :=
  hasSum_qAppellSeq_egf_of_hasSum (qEulerPoly_def q) hq0 hq1 hxt
    (summable_abs_qEulerNum_egf hq0.le ht) (hasSum_qEulerNum_egf hq0 hq1 ht)

/-- Closed-form analytic generating function (`tsum` form) for the $q$-Euler polynomials when
$0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_qEulerPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qEulerPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 / (qExp q t + 1)) * qExp q (x * t) := (hasSum_qEulerPoly_egf hq0 hq1 ht hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty G_{n, q}(x) \frac{t^n}{[n]_q!} = \frac{2 t}{e_q(t) + 1} e_q(x t)$ for the
generating-function $q$-Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t / (qExp q t + 1)) * qExp q (x * t)) :=
  hasSum_qAppellSeq_egf_of_hasSum (qGenocchiEgfPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiEgfNum_egf hq0.le ht) (hasSum_qGenocchiEgfNum_egf hq0 hq1 ht)

/-- Closed-form analytic generating function (`tsum` form) for the generating-function $q$-Genocchi
polynomials when $0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_qGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t / (qExp q t + 1)) * qExp q (x * t) :=
  (hasSum_qGenocchiEgfPoly_egf hq0 hq1 ht hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty G_{n, q}(x) \frac{t^n}{[n]_q!} = \frac{2 t}{e_q(t) + t - 1} e_q(x t)$ for the
normalized determinant $q$-Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t / (qExp q t + t - 1)) * qExp q (x * t)) :=
  hasSum_qAppellSeq_egf_of_hasSum (qGenocchiDetPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiDetNum_egf hq0.le ht) (hasSum_qGenocchiDetNum_egf hq0 hq1 ht ht0)

/-- Closed-form analytic generating function (`tsum` form) for the normalized determinant
$q$-Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_qGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t / (qExp q t + t - 1)) * qExp q (x * t) :=
  (hasSum_qGenocchiDetPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty B_{n, q}^{[2]}(x) \frac{t^n}{[n]_q!} =
\left(\frac{t}{e_q(t) - 1}\right)^2 e_q(x t)$ for the 2-iterated $q$-Bernoulli polynomials when
$0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_iteratedQBernoulliPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (iteratedQBernoulliPoly q n).eval x * t ^ n / qFactorial q n)
      ((t / (qExp q t - 1)) ^ 2 * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (iteratedQBernoulliPoly_def q) hq0 hq1 hxt
    (summable_abs_qBernoulliNum_egf hq0.le ht) (summable_abs_qBernoulliNum_egf hq0.le ht)
    (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0) (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0) (by ring)

/-- Closed-form analytic generating function (`tsum` form) for the 2-iterated $q$-Bernoulli
polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_iteratedQBernoulliPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (iteratedQBernoulliPoly q n).eval x * t ^ n / qFactorial q n) =
      (t / (qExp q t - 1)) ^ 2 * qExp q (x * t) :=
  (hasSum_iteratedQBernoulliPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty E_{n, q}^{[2]}(x) \frac{t^n}{[n]_q!} =
\left(\frac{2}{e_q(t) + 1}\right)^2 e_q(x t)$ for the 2-iterated $q$-Euler polynomials when
$0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_iteratedQEulerPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (iteratedQEulerPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 / (qExp q t + 1)) ^ 2 * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (iteratedQEulerPoly_def q) hq0 hq1 hxt
    (summable_abs_qEulerNum_egf hq0.le ht) (summable_abs_qEulerNum_egf hq0.le ht)
    (hasSum_qEulerNum_egf hq0 hq1 ht) (hasSum_qEulerNum_egf hq0 hq1 ht) (by ring)

/-- Closed-form analytic generating function (`tsum` form) for the 2-iterated $q$-Euler polynomials
when $0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_iteratedQEulerPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (iteratedQEulerPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 / (qExp q t + 1)) ^ 2 * qExp q (x * t) :=
  (hasSum_iteratedQEulerPoly_egf hq0 hq1 ht hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty G_{n, q}^{[2]}(x) \frac{t^n}{[n]_q!} =
\left(\frac{2 t}{e_q(t) + 1}\right)^2 e_q(x t)$ for the generating-function 2-iterated $q$-Genocchi
polynomials when $0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_iteratedQGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (iteratedQGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t / (qExp q t + 1)) ^ 2 * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (iteratedQGenocchiEgfPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiEgfNum_egf hq0.le ht) (summable_abs_qGenocchiEgfNum_egf hq0.le ht)
    (hasSum_qGenocchiEgfNum_egf hq0 hq1 ht) (hasSum_qGenocchiEgfNum_egf hq0 hq1 ht) (by ring)

/-- Closed-form analytic generating function (`tsum` form) for the generating-function 2-iterated
$q$-Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_iteratedQGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (iteratedQGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t / (qExp q t + 1)) ^ 2 * qExp q (x * t) :=
  (hasSum_iteratedQGenocchiEgfPoly_egf hq0 hq1 ht hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty G_{n, q}^{[2]}(x) \frac{t^n}{[n]_q!} =
\left(\frac{2 t}{e_q(t) + t - 1}\right)^2 e_q(x t)$ for the normalized determinant 2-iterated
$q$-Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_iteratedQGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (iteratedQGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t / (qExp q t + t - 1)) ^ 2 * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (iteratedQGenocchiDetPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiDetNum_egf hq0.le ht) (summable_abs_qGenocchiDetNum_egf hq0.le ht)
    (hasSum_qGenocchiDetNum_egf hq0 hq1 ht ht0) (hasSum_qGenocchiDetNum_egf hq0 hq1 ht ht0)
    (by ring)

/-- Closed-form analytic generating function (`tsum` form) for the normalized determinant
2-iterated $q$-Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem tsum_iteratedQGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (iteratedQGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t / (qExp q t + t - 1)) ^ 2 * qExp q (x * t) :=
  (hasSum_iteratedQGenocchiDetPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty {}_B E_{n, q}(x) \frac{t^n}{[n]_q!} =
\frac{2 t}{(e_q(t) - 1)(e_q(t) + 1)} e_q(x t)$ for the $q$-Bernoulli–Euler polynomials when
$0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem hasSum_qBernoulliEulerPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qBernoulliEulerPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t / ((qExp q t - 1) * (qExp q t + 1))) * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (qBernoulliEulerPoly_def q) hq0 hq1 hxt
    (summable_abs_qEulerNum_egf hq0.le ht) (summable_abs_qBernoulliNum_egf hq0.le ht)
    (hasSum_qEulerNum_egf hq0 hq1 ht) (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0)
    (by rw [div_mul_div_comm]; ring)

/-- Closed-form analytic generating function (`tsum` form) for the $q$-Bernoulli–Euler polynomials
when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_qBernoulliEulerPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : |t| < 1 / 2)
    (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qBernoulliEulerPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t / ((qExp q t - 1) * (qExp q t + 1))) * qExp q (x * t) :=
  (hasSum_qBernoulliEulerPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty {}_B G_{n, q}(x) \frac{t^n}{[n]_q!} =
\frac{2 t^2}{(e_q(t) - 1)(e_q(t) + 1)} e_q(x t)$ for the generating-function
$q$-Bernoulli–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qBernoulliGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qBernoulliGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t ^ 2 / ((qExp q t - 1) * (qExp q t + 1))) * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (qBernoulliGenocchiEgfPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiEgfNum_egf hq0.le ht) (summable_abs_qBernoulliNum_egf hq0.le ht)
    (hasSum_qGenocchiEgfNum_egf hq0 hq1 ht) (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0)
    (by rw [div_mul_div_comm]; ring)

/-- Closed-form analytic generating function (`tsum` form) for the generating-function
$q$-Bernoulli–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem tsum_qBernoulliGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qBernoulliGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t ^ 2 / ((qExp q t - 1) * (qExp q t + 1))) * qExp q (x * t) :=
  (hasSum_qBernoulliGenocchiEgfPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty {}_B G_{n, q}(x) \frac{t^n}{[n]_q!} =
\frac{2 t^2}{(e_q(t) - 1)(e_q(t) + t - 1)} e_q(x t)$ for the normalized determinant
$q$-Bernoulli–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qBernoulliGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qBernoulliGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n)
      ((2 * t ^ 2 / ((qExp q t - 1) * (qExp q t + t - 1))) * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (qBernoulliGenocchiDetPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiDetNum_egf hq0.le ht) (summable_abs_qBernoulliNum_egf hq0.le ht)
    (hasSum_qGenocchiDetNum_egf hq0 hq1 ht ht0) (hasSum_qBernoulliNum_egf hq0 hq1 ht ht0)
    (by rw [div_mul_div_comm]; ring)

/-- Closed-form analytic generating function (`tsum` form) for the normalized determinant
$q$-Bernoulli–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem tsum_qBernoulliGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qBernoulliGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n) =
      (2 * t ^ 2 / ((qExp q t - 1) * (qExp q t + t - 1))) * qExp q (x * t) :=
  (hasSum_qBernoulliGenocchiDetPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty {}_E G_{n, q}(x) \frac{t^n}{[n]_q!} = \frac{4 t}{(e_q(t) + 1)^2} e_q(x t)$ for
the generating-function $q$-Euler–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qEulerGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qEulerGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n)
      ((4 * t / (qExp q t + 1) ^ 2) * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (qEulerGenocchiEgfPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiEgfNum_egf hq0.le ht) (summable_abs_qEulerNum_egf hq0.le ht)
    (hasSum_qGenocchiEgfNum_egf hq0 hq1 ht) (hasSum_qEulerNum_egf hq0 hq1 ht)
    (by rw [div_mul_div_comm]; ring)

/-- Closed-form analytic generating function (`tsum` form) for the generating-function
$q$-Euler–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, and $|(1 - q)(x t)| < 1$. -/
theorem tsum_qEulerGenocchiEgfPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qEulerGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n) =
      (4 * t / (qExp q t + 1) ^ 2) * qExp q (x * t) :=
  (hasSum_qEulerGenocchiEgfPoly_egf hq0 hq1 ht hxt).tsum_eq

/-- Real square-root generating function (`HasSum` form)
$\sum_{n = 0}^\infty {}_E G_{n, q}(x) \frac{t^n}{[n]_q!} =
\left(\frac{2 \sqrt{t}}{e_q(t) + 1}\right)^2 e_q(x t)$ for the generating-function
$q$-Euler–Genocchi polynomials when $0 < q < 1$, $0 \le t$, $|t| < 1 / 2$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qEulerGenocchiEgfPoly_egf_sqrt {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 ≤ t) (ht : |t| < 1 / 2) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qEulerGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n)
      (((2 * Real.sqrt t / (qExp q t + 1)) ^ 2) * qExp q (x * t)) := by
  have hsq : (2 * Real.sqrt t / (qExp q t + 1)) ^ 2 = 4 * t / (qExp q t + 1) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht0]; ring
  rw [hsq]; exact hasSum_qEulerGenocchiEgfPoly_egf hq0 hq1 ht hxt

/-- Real square-root generating function (`tsum` form) for the generating-function
$q$-Euler–Genocchi polynomials when $0 < q < 1$, $0 \le t$, $|t| < 1 / 2$, and
$|(1 - q)(x t)| < 1$. -/
theorem tsum_qEulerGenocchiEgfPoly_egf_sqrt {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht0 : 0 ≤ t) (ht : |t| < 1 / 2) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qEulerGenocchiEgfPoly q n).eval x * t ^ n / qFactorial q n) =
      ((2 * Real.sqrt t / (qExp q t + 1)) ^ 2) * qExp q (x * t) :=
  (hasSum_qEulerGenocchiEgfPoly_egf_sqrt hq0 hq1 ht0 ht hxt).tsum_eq

/-- Closed-form analytic generating function (`HasSum` form)
$\sum_{n = 0}^\infty {}_E G_{n, q}(x) \frac{t^n}{[n]_q!} =
\frac{4 t}{(e_q(t) + 1)(e_q(t) + t - 1)} e_q(x t)$ for the normalized determinant
$q$-Euler–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem hasSum_qEulerGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    HasSum (fun n : ℕ ↦ (qEulerGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n)
      ((4 * t / ((qExp q t + 1) * (qExp q t + t - 1))) * qExp q (x * t)) :=
  hasSum_iteratedQAppellSeq_egf_of_hasSum (qEulerGenocchiDetPoly_def q) hq0 hq1 hxt
    (summable_abs_qGenocchiDetNum_egf hq0.le ht) (summable_abs_qEulerNum_egf hq0.le ht)
    (hasSum_qGenocchiDetNum_egf hq0 hq1 ht ht0) (hasSum_qEulerNum_egf hq0 hq1 ht)
    (by rw [div_mul_div_comm]; ring)

/-- Closed-form analytic generating function (`tsum` form) for the normalized determinant
$q$-Euler–Genocchi polynomials when $0 < q < 1$, $|t| < 1 / 2$, $t \ne 0$, and
$|(1 - q)(x t)| < 1$. -/
theorem tsum_qEulerGenocchiDetPoly_egf {q x t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : |t| < 1 / 2) (ht0 : t ≠ 0) (hxt : |(1 - q) * (x * t)| < 1) :
    (∑' n : ℕ, (qEulerGenocchiDetPoly q n).eval x * t ^ n / qFactorial q n) =
      (4 * t / ((qExp q t + 1) * (qExp q t + t - 1))) * qExp q (x * t) :=
  (hasSum_qEulerGenocchiDetPoly_egf hq0 hq1 ht ht0 hxt).tsum_eq

/-! ### Intended-domain non-vacuity and discrepancy witnesses -/

/-- Concrete intended-domain witness at $q = 1 / 2$, $t = 1 / 4$, $x = 1$ confirming joint
consistency of the analytic $q$-Bernoulli–Euler generating-function hypotheses with a nonzero
closed-form sum. -/
theorem hasSum_qBernoulliEulerPoly_egf_half_witness :
    HasSum
      (fun n : ℕ ↦ (qBernoulliEulerPoly (1 / 2 : ℝ) n).eval 1 * (1 / 4 : ℝ) ^ n /
        qFactorial (1 / 2 : ℝ) n)
      ((2 * (1 / 4 : ℝ) / ((qExp (1 / 2) (1 / 4) - 1) * (qExp (1 / 2) (1 / 4) + 1))) *
        qExp (1 / 2) ((1 : ℝ) * (1 / 4))) ∧
      ((2 * (1 / 4 : ℝ) / ((qExp (1 / 2) (1 / 4) - 1) * (qExp (1 / 2) (1 / 4) + 1))) *
        qExp (1 / 2) ((1 : ℝ) * (1 / 4))) ≠ 0 := by
  refine ⟨hasSum_qBernoulliEulerPoly_egf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  have hsub : qExp (1 / 2 : ℝ) (1 / 4) - 1 ≠ 0 :=
    sub_ne_zero.mpr (qExp_ne_one_of_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hadd : qExp (1 / 2 : ℝ) (1 / 4) + 1 ≠ 0 :=
    qExp_add_one_ne_zero (by norm_num) (by norm_num) (by norm_num)
  have hexp : qExp (1 / 2 : ℝ) ((1 : ℝ) * (1 / 4)) ≠ 0 := by
    rw [qExp_eq_inv_qPochhammerInf (by norm_num) (by norm_num)]
    exact one_div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num)
      (by norm_num))
  exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero hsub hadd)) hexp

/-- Concrete discrepancy witness at $q = 1 / 2$, $t = 1 / 4$ showing that the closed-form analytic
generating function $\frac{2 t}{e_q(t) + t - 1}$ of `Papers.«arxiv-1606.04265».qGenocchiDetNum`
differs from the closed-form analytic generating function $\frac{2 t}{e_q(t) + 1}$ of
`Papers.«arxiv-1606.04265».qGenocchiEgfNum`. -/
theorem qGenocchiDet_egf_ne_qGenocchiEgf_egf_half :
    2 * (1 / 4 : ℝ) / (qExp (1 / 2) (1 / 4) + 1 / 4 - 1) ≠
      2 * (1 / 4 : ℝ) / (qExp (1 / 2) (1 / 4) + 1) := by
  have hdet : qExp (1 / 2 : ℝ) (1 / 4) + 1 / 4 - 1 ≠ 0 :=
    qExp_add_sub_one_ne_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hegf : qExp (1 / 2 : ℝ) (1 / 4) + 1 ≠ 0 :=
    qExp_add_one_ne_zero (by norm_num) (by norm_num) (by norm_num)
  intro heq
  have hmul := (div_eq_div_iff hdet hegf).mp heq
  linarith

end Papers.arxiv_1606_04265
